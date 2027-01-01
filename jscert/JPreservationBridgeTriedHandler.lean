import JPreservationBridgeTriedExtend

/-!
The empty transfer may originate in the handler itself, in the
cleanup after a handler, or in cleanup after an empty try. The effect
shown here is for the corrected ES5 execution relation.
-/
namespace JsProof.JSCert.Typed.Invariant.Script.Comparison.Tried
open Concrete Total Window Control
open JsProof.Test262
open JsProof.Test262.Completions (Scalar Assertion Observation World Completion Event returned)
open JsProof.Test262.Completions.Flow (Statement evaluate Listed driver)
open JsProof.Test262.Runtime (Lexeme)
open Cases
open Switch (Exact)
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false
attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st mid post : St} {cx : Ctx} {strict : Bool} {a : Assertion}


open Posted (Jump)
open Total.Heap
variable {n : Nat}

def Route.count : Route → Nat
  | .cleanup => 0
  | _ => 1

theorem jump_effect (bridge : Projects (Execution.Derives cfg))
    (hs : StateOK st.val) (hc : Context st.val cx.val) (again : Bool) :
    Effect cfg st.val cx.val ((jump again).branch []) st.val (Numeric.transfer again) := by
  have effect := (jump again).inside (st := st) (cx := cx) bridge hs hc []
  cases again <;> exact effect

theorem overrides (again : Bool) (r : T) :
    carry r (Numeric.transfer again) = Numeric.transfer again := by
  cases again <;> rfl

theorem Route.effect (which : Route) (again : Bool)
    (bridge : Projects (Execution.Derives cfg)) (hs : StateOK st.val)
    (hc : Context st.val cx.val) (alloc : Allocation st.val n) :
    ∃ post : St, Extension st post n which.count ∧
      Effect cfg st.val cx.val (which.ast again) post.val (Numeric.transfer again) := by
  cases which with
  | cleanup =>
    have head := arm_effect (st := st) (cx := cx) bridge hs hc []
    have jump := jump_effect (st := st) (cx := cx) bridge hs hc again
    have all := head.protect jump
    rw [overrides] at all
    exact ⟨st,.empty hs alloc,all⟩
  | handler reason k =>
    have ready : Catch.Ready st.val cx.val k.key (scalar reason.value) n :=
      ⟨hs,hc,alloc,k.valid,.primitive reason.literal.value⟩
    let t : St := ⟨_,ready.typed st.property cx.property⟩
    let child : Ctx := ⟨_,ready.has_context st.property cx.property⟩
    have body := Series.literal_throw (st := st) (cx := cx) bridge reason.literal hs hc
    have handler := jump_effect (st := t) (cx := child) bridge ready.finish ready.catch_ctx again
    exact ⟨t,Extension.fresh (k := k.key) (v := scalar reason.value) hs alloc ready.finish rfl,
      Catch.catch_only bridge (Sequence.singleton_block body).effect alloc k.valid ready.value
        (Catch.all_canonical _) handler⟩
  | both reason k =>
    have ready : Catch.Ready st.val cx.val k.key (scalar reason.value) n :=
      ⟨hs,hc,alloc,k.valid,.primitive reason.literal.value⟩
    let t : St := ⟨_,ready.typed st.property cx.property⟩
    let child : Ctx := ⟨_,ready.has_context st.property cx.property⟩
    have extend : Extension st t n 1 :=
      Extension.fresh (k := k.key) (v := scalar reason.value) hs alloc ready.finish rfl
    have body := Series.literal_throw (st := st) (cx := cx) bridge reason.literal hs hc
    have handler := arm_effect (st := t) (cx := child) bridge ready.finish ready.catch_ctx []
    have jump := jump_effect (st := t) (cx := cx) bridge ready.finish (hc.later extend.later) again
    have all := Catch.catch_finally bridge (Sequence.singleton_block body).effect alloc k.valid
      ready.value (Catch.all_canonical _) handler jump
    rw [overrides] at all
    exact ⟨t,extend,all⟩

end JsProof.JSCert.Typed.Invariant.Script.Comparison.Tried
