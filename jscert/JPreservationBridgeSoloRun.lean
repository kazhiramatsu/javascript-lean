import JPreservationBridgeSolo

/-! The label consumes a matching break and preserves its payload.
    The unvisited suffix is present in both syntax trees. -/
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
open JsProof.Test262.Completions.Flow (evaluate Listed)
open JsProof.Test262.Completions (Assertion Observation World)


theorem labeled_jump (a b : Arm) (s : Completions.State) :
    evaluate 1 2 (.block ((values a ++ [stopHere]) ++ values b)) s =
      some (⟨.stop (some labelName),output a⟩,s) := by
  have last : Listed (evaluate 1 1) [stopHere] s ⟨.stop (some labelName),none⟩ s :=
    .exit rfl (by decide)
  have start : Listed (evaluate 1 1) (values a ++ [stopHere]) s
      ⟨.stop (some labelName),output a⟩ s :=
    Completions.Flow.appended (block_list a s) rfl last
  exact (Completions.Flow.cutShort start (by intro bad; cases bad) (values b)).replay

theorem empty_choice (x : Constant) (s : Completions.State) :
    evaluate 1 3 (.choose (.literal x.value) .blank .blank) s =
      some (Completions.undefined,s.emit (.choose x.value.test)) := by
  exact Completions.Flow.branch (test := .literal x.value) (b := x.value.test)
    (yes := evaluate 1 2 .blank) (no := evaluate 1 2 .blank)
    (s := s) (t := s) (c := Completions.empty) rfl (by cases x.value.test <;> rfl)

theorem Solo.level (q : Solo) (s : Completions.State) :
    evaluate 1 3 q.statement s = some (⟨.normal,q.current⟩,q.after s) := by
  cases q with
  | single p => exact p.level s
  | emptyIf a => exact empty_choice a s
  | labeled a =>
    have same : (Solo.labeled a).after s = s := by simp [after,events]
    rw [same]
    rfl
  | leave a b =>
    have same : (Solo.leave a b).after s = s := by simp [after,events]
    rw [same]
    change (do
      let (c,t) ← evaluate 1 2 (.block ((values a ++ [stopHere]) ++ values b)) s
      pure (c.label labelName,t)) = _
    rw [labeled_jump]
    rfl

theorem Solo.runs (q : Solo) (s : Completions.State) :
    q.flow.run 4 1 s = some (⟨.normal,q.current⟩,q.after s) := by
  have body : Listed (evaluate 1 3) [q.statement] s ⟨.normal,q.current⟩ (q.after s) := by
    rw [← Completions.append_empty ⟨.normal,q.current⟩]
    exact .step (q.level s) rfl .done
  exact Completions.Flow.script_iff.mpr ⟨s,s,rfl,rfl,body.replay⟩

theorem Solo.modern_result (q : Solo) {d r : Nat}
    {s t : Completions.State} {c : Completions.Completion}
    (run : q.flow.run d r s = some (c,t)) : c = ⟨.normal,q.current⟩ ∧ t = q.after s := by
  have more := q.flow.grows (Nat.le_max_left d 4) (Nat.le_max_left r 1) _ _ _ run
  have lock := q.flow.grows (Nat.le_max_right d 4) (Nat.le_max_right r 1) _ _ _ (q.runs s)
  exact Prod.mk.inj (Option.some.inj (more.symm.trans lock))

end JsProof.JSCert.Typed.Invariant.Script.Comparison
