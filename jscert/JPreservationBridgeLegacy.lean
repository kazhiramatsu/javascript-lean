import JPreservationBridgeBlocks
import JPreservationCatchUnusedEffect

/-!
ES5 effects for cleanup and catch. Catch allocates an environment.
A following finally runs in the restored context and leaves that
record in the state even if the catch body has no result value.
-/
namespace JsProof.JSCert.Typed.Invariant.Script.Comparison
open Concrete Total Window Control
open JsProof.Test262
open JsProof.Test262.Completions (Scalar)
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

attribute [local irreducible] JsProof.JSCert.Concrete.op

open JsProof.Test262.Completions.Flow (Statement)
open JsProof.Test262.Runtime (Lexeme)
open Total.Heap
open Sequence (Saved)
open Series (Plan)

variable {cfg : Input} {st : St} {cx : Ctx} {n : Nat}


def Construct.store (s : T) (n : Nat) : Construct → T
  | .caught r key _ _ => Catch.written s n key.key (scalar r.value)
  | _ => s

theorem captured (bridge : Projects (Execution.Derives cfg))
    (hs : StateOK st.val) (hc : Context st.val cx.val) (alloc : Allocation st.val n)
    (reason : Constant) (k : Binder) (h : Arm) (f : Option Arm) :
    let p := Construct.caught reason k h f
    Effect cfg st.val cx.val p.code (p.store st.val n) (result "normal" (slot p.payload)) := by
  have ready : Catch.Ready st.val cx.val k.key (scalar reason.value) n :=
    ⟨hs,hc,alloc,k.valid,.primitive reason.literal.value⟩
  let t : St := ⟨_,ready.typed st.property cx.property⟩
  let child : Ctx := ⟨_,ready.has_context st.property cx.property⟩
  have first := Series.literal_throw (st := st) (cx := cx) bridge reason.literal hs hc
  have body := (Sequence.singleton_block first).effect
  have handler := arm_effect (st := t) (cx := child) bridge ready.finish ready.catch_ctx h
  cases f with
  | none =>
    exact Catch.catch_only bridge body alloc k.valid ready.value (Catch.all_canonical _) handler
  | some f =>
    have restored : Context t.val cx.val :=
      hc.later ((Catch.written_frame alloc _ _).later hs)
    have cleanup := arm_effect (st := t) (cx := cx) bridge ready.finish restored f
    have eff := Catch.catch_finally bridge body alloc k.valid ready.value (Catch.all_canonical _)
      handler cleanup
    rw [carry_normal] at eff
    exact eff

theorem bypassed (bridge : Projects (Execution.Derives cfg))
    (hs : StateOK st.val) (hc : Context st.val cx.val)
    (a : Arm) (k : Binder) (h : Arm) (f : Option Arm) :
    let p := Construct.skipped a k h f
    Effect cfg st.val cx.val p.code st.val (result "normal" (slot p.payload)) := by
  have body := arm_effect (st := st) (cx := cx) bridge hs hc a
  have handler := arm_effect (st := st) (cx := cx) bridge hs hc h
  have ok : ((result "normal" (slot (output a))).atN 0).tag ≠ "restype_throw" :=
    by exact (by decide : ("restype_normal" : String) ≠ "restype_throw")
  cases f with
  | none => exact Catch.unused body ok k.valid handler.source handler.statement .skip
  | some f =>
    have cleanup := arm_effect (st := st) (cx := cx) bridge hs hc f
    have ignored := Catch.unused body ok k.valid handler.source handler.statement (.cleanup cleanup)
    rw [carry_normal] at ignored
    exact ignored

theorem Construct.effect (p : Construct) (bridge : Projects (Execution.Derives cfg))
    (hs : StateOK st.val) (hc : Context st.val cx.val) (alloc : Allocation st.val n) :
    Effect cfg st.val cx.val p.code (p.store st.val n) (result "normal" (slot p.payload)) := by
  cases p with
  | choice b xs alt => exact choice_effect (st := st) (cx := cx) bridge hs hc b xs alt
  | idle a =>
    have body := arm_effect (st := st) (cx := cx) bridge hs hc a
    exact Loop.idle (st := st) (cx := cx) bridge hs hc body.source body.statement
  | stop a => exact stop_effect (st := st) (cx := cx) bridge hs hc a
  | protect a f =>
    have main := arm_effect (st := st) (cx := cx) bridge hs hc a
    have last := arm_effect (st := st) (cx := cx) bridge hs hc f
    have run := main.protect last
    rw [carry_normal] at run
    exact run
  | skipped a k h f => exact bypassed (st := st) (cx := cx) bridge hs hc a k h f
  | caught r k h f => exact captured (st := st) (cx := cx) bridge hs hc alloc r k h f

theorem store_unchanged (s : T) (n : Nat) (alloc : Allocation s n) (p : Construct) :
    (p.store s n).atN 0 = s.atN 0 ∧
    ∀ q, q ≠ index n → getKey ((p.store s n).atN 1) q = getKey (s.atN 1) q := by
  cases p with
  | caught r k h f =>
    have new := alloc.env_alloc nilV (envDecl (Catch.cell k.key (scalar r.value)))
    exact ⟨new.2.2.2.2,new.2.2.2.1⟩
  | _ => exact ⟨rfl,fun _ _ => rfl⟩

theorem stored_catch (alloc : Allocation st.val n)
    (reason : Constant) (k : Binder) (h : Arm) (f : Option Arm) :
    let post := (Construct.caught reason k h f).store st.val n
    post ≠ st.val ∧ Allocation post (n+1) ∧
      Catch.lookupBinding post n k.key = pair Catch.fixedKey (scalar reason.value) :=
  ⟨Catch.written_distinct alloc _ _,alloc.env_step _,Catch.written_lookup alloc _ _⟩

theorem Construct.plan (p : Construct) (bridge : Projects (Execution.Derives cfg))
    (hs : StateOK st.val) (hc : Context st.val cx.val) (alloc : Allocation st.val n)
    (prior : Constant) :
    Plan cfg st cx [Series.evaluate prior.term,p.code] (p.store st.val n)
      (result "normal" (scalar (p.legacy prior))) := by
  have earlier := Series.literal_normal (st := st) (cx := cx) bridge prior.literal hs hc
  have now := p.effect (st := st) (cx := cx) bridge hs hc alloc
  have h := (Plan.first (st := st) (cx := cx) earlier).next
    (.inr (.primitive prior.literal.value)) now
  have carried : Sequence.fill (scalar prior.value) (result "normal" (slot p.payload)) =
      result "normal" (scalar (p.legacy prior)) := by
    unfold legacy
    cases p.payload <;> rfl
  rw [carried] at h
  exact h

end JsProof.JSCert.Typed.Invariant.Script.Comparison
