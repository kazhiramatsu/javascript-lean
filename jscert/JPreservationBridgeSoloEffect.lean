import JPreservationBridgeSolo

/-!
On the JSCert side, a missing alternate follows the false branch.
A break to this label carries the last value but skips the rest.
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


theorem if_only (bridge : Projects (Execution.Derives cfg))
    (hs : StateOK st.val) (hc : Context st.val cx.val) (x : Constant) :
    Effect cfg st.val cx.val (Solo.emptyIf x).code st.val (result "normal") := by
  have test := Branch.atomic_all (st := st) (cx := cx) (.literal x.literal) hs hc bridge
  have body := arm_effect (st := st) (cx := cx) bridge hs hc []
  cases e : Branch.truth (scalar x.value) with
  | false =>
    rw [e] at test
    exact Branch.compose test (.skip body.source body.statement)
  | true =>
    rw [e] at test
    exact Branch.compose test (.positive body .none Branch.absent_stat)

theorem leave_effect (bridge : Projects (Execution.Derives cfg))
    (hs : StateOK st.val) (hc : Context st.val cx.val) (a b : Arm) :
    Effect cfg st.val cx.val (Solo.leave a b).code st.val (result "normal" (slot (output a))) := by
  let key : E .t_string := ⟨labelKey,name_ok.typed⟩
  have leaves := Labeled.stop_at (st := st) (cx := cx) (key := key) bridge hs hc name_ok
  have eq : (Labeled.stopAt key).val = stopLabel := by
    change op {} "stat_break" [op {} "label_string" [labelKey]] = _
    rw [Labeled.named_code name_ok]
    exact node_eq r907 (single_ok (Labeled.named_label name_ok).clean)
  rw [eq] at leaves
  have front := arm_plan (st := st) (cx := cx) bridge hs hc a
  have step := front.next (saved a _) leaves
  rw [Sequence.filled (saved a st.val)] at step
  have tail := arm_plan (st := st) (cx := cx) bridge hs hc b
  have full := step.skip (by change "restype_break" ≠ "restype_normal"; decide) tail.each
  have hit := Labeled.label name_ok full.asBlock.effect
  rw [Labeled.matched] at hit
  exact hit

theorem Solo.effect (q : Solo) (bridge : Projects (Execution.Derives cfg))
    (hs : StateOK st.val) (hc : Context st.val cx.val) (alloc : Allocation st.val n) :
    Effect cfg st.val cx.val q.code (q.store st.val n) (result "normal" (slot q.old)) := by
  cases q with
  | single p => exact p.effect (st := st) (cx := cx) bridge hs hc alloc
  | emptyIf x => exact if_only (st := st) (cx := cx) bridge hs hc x
  | leave a b => exact leave_effect (st := st) (cx := cx) bridge hs hc a b
  | labeled x =>
    have eff := Series.literal_normal (st := st) (cx := cx) bridge x.literal hs hc
    have out := Labeled.label name_ok eff
    rw [Labeled.if_miss (by rfl)] at out
    exact out

end JsProof.JSCert.Typed.Invariant.Script.Comparison
