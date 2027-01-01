import JPreservationBridgeTriedSyntax

/-!
A caught value lives in a fresh environment, leaving all earlier
bindings and object records intact. This lets us resume in the caller
without conflating successful recovery with a rollback.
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

structure Extension (s t : St) (n count : Nat) : Prop where
  state : StateOK t.val
  later : Later s.val t.val
  allocation : Allocation t.val (n + count)
  objects : t.val.atN 0 = s.val.atN 0
  environments : ∀ k, Bound (s.val.atN 1) k →
    getKey (t.val.atN 1) k = getKey (s.val.atN 1) k

variable {count : Nat}

theorem Extension.empty (state : StateOK st.val) (alloc : Allocation st.val n) :
    Extension st st n 0 := ⟨state,.refl _,alloc,rfl,fun _ _ => rfl⟩

theorem Extension.fresh {k v : T} (state : StateOK st.val) (alloc : Allocation st.val n)
    (finish : StateOK mid.val) (eq : mid.val = Catch.written st.val n k v) :
    Extension st mid n 1 := by
  have fresh := alloc.env_alloc nilV (envDecl (Catch.cell k v))
  refine ⟨finish,?_,?_,?_,?_⟩
  · rw [eq]; exact (Catch.written_frame alloc _ _).later state
  · rw [eq]; exact fresh.2.1
  · rw [eq]; exact fresh.2.2.2.2
  · intro l live
    rw [eq]
    exact fresh.2.2.2.1 l (fun h => alloc.future_env (Nat.le_refl _) (h ▸ live))

theorem Extension.binding {addr key v : T} {free : Bool}
    (h : Extension st mid n count)
    (before : Numeric.LocalAt cx addr key free st v) : Numeric.LocalAt cx addr key free mid v := by
  obtain ⟨context,d,cell⟩ := before
  exact ⟨context.later h.later,d,⟨⟨h.state,(h.environments addr cell.live).trans cell.hit⟩,
    cell.value_at⟩⟩

theorem Extension.object (h : Extension st mid n count) (l : T) :
    getObj mid.val l = getObj st.val l := by
  simp only [getObj,h.objects]

theorem Extension.same (h : Extension st mid n count) (l : T) (k : Objects.Key) :
    Property.readOwn mid.val l k = Property.readOwn st.val l k := by
  unfold Property.readOwn
  rw [h.object]

theorem Extension.table (h : Extension st mid n count) (before : Property.Table st) :
    Property.Table mid :=
  ⟨h.state,before.context.later h.later,by intro k; rw [h.object]; exact before.slots k,
    (h.object _).trans before.proto,(h.same _ _).trans before.absent⟩

theorem Extension.global {word v} (h : Extension st mid n count)
    (before : Numeric.GlobalAt word st v) : Numeric.GlobalAt word mid v := by
  obtain ⟨base,eq,current⟩ := before
  exact ⟨base,eq,h.table current.table,current.name,(h.same _ _).trans current.found⟩

end JsProof.JSCert.Typed.Invariant.Script.Comparison.Tried
