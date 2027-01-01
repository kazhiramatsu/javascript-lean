import JPreservationBridgeModern

/-! Finalizers, catch logs and direct evaluation of the same nested
    script at the Test262 driver's budgets and all greater budgets. -/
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
open JsProof.Test262.Completions.Flow (evaluate sequence_iff Listed)
open JsProof.Test262.Completions (returned)


theorem cleanup_run {body : Completions.Action} {s t : Completions.State}
    {slot : Option Scalar} (run : body s = some (⟨.normal,slot⟩,t)) (f : Arm) :
    Completions.Flow.finalize body (some (evaluate 1 2 (statements f))) s =
      some (returned (slot.getD .undef),t.emit .finallyBlock) := by
  have h := Completions.Flow.cleanup_result run (block_run f (t.emit .finallyBlock))
  rw [Completions.cleanup_normal] at h
  exact h

theorem final_run (xs f : Arm) (s : Completions.State) :
    let p := Construct.protect xs f
    evaluate 1 3 p.statement s = some (returned p.modern,p.after s) :=
  cleanup_run (Completions.Flow.no_catch none (block_run xs s) (by intro bad; cases bad)) f

theorem skipped_run (xs : Arm) (k : Binder) (h : Arm) (f : Option Arm)
    (s : Completions.State) :
    let p := Construct.skipped xs k h f
    evaluate 1 3 p.statement s = some (returned p.modern,p.after s) := by
  let main := evaluate 1 2 (statements xs)
  let handler := some (evaluate 1 2 (statements h))
  have bypass : Completions.Flow.handle main handler s = some (⟨.normal,output xs⟩,s) :=
    Completions.Flow.no_catch handler (block_run xs s) (by intro e; cases e)
  cases f with
  | none =>
    change Completions.Flow.finalize (Completions.Flow.handle main handler) none s = _
    rw [Completions.Flow.finalize,bypass]
    dsimp only [Option.bind_eq_bind,Option.bind]
    rw [Completions.Completion.hasValue]
    have same : (Construct.skipped xs k h none).after s = s := by
      simp [Construct.after,Construct.events]
    rw [same]
    rfl
  | some f => exact cleanup_run bypass f

theorem handler_run (r : Constant) (k : Binder) (h : Arm) (f : Option Arm)
    (s : Completions.State) :
    let p := Construct.caught r k h f
    evaluate 1 3 p.statement s = some (returned p.modern,p.after s) := by
  let body := evaluate 1 2 (.block [.raise r.value])
  let invoke := Completions.Flow.handle body (some (evaluate 1 2 (statements h)))
  have failed : body s = some (⟨.thrown,some r.value⟩,s) := rfl
  have handled : invoke s = some (⟨.normal,output h⟩,s.emit (.caught r.value)) := by
    unfold invoke
    rw [Completions.Flow.caught failed]
    exact block_run _ _
  cases f with
  | none =>
    change Completions.Flow.finalize invoke none s = _
    rw [Completions.Flow.finalize,handled]
    dsimp only [Option.bind_eq_bind,Option.bind]
    rw [Completions.Completion.hasValue]
    rfl
  | some f =>
    have tail := cleanup_run handled f
    have order : (s.emit (.caught r.value)).emit .finallyBlock =
        (Construct.caught r k h (some f)).after s := by
      simp [Completions.State.emit,Construct.after,Construct.events]
    rw [order] at tail
    exact tail

theorem Construct.level (p : Construct) (s : Completions.State) :
    evaluate 1 3 p.statement s = some (returned p.modern,p.after s) := by
  cases p with
  | choice b xs alt => exact choose_run b xs alt s
  | idle _ => rfl
  | stop xs => exact stop_run xs s
  | protect xs f => exact final_run xs f s
  | skipped xs k h f => exact skipped_run xs k h f s
  | caught r k h f => exact handler_run r k h f s

theorem Construct.runs (p : Construct) (prior : Constant) (s : Completions.State) :
    (p.flow prior).run 4 1 s = some (returned p.modern,p.after s) := by
  have front : evaluate 1 3 (.value prior.value) s = some (returned prior.value,s) := rfl
  have back : Listed (evaluate 1 3) [p.statement] s (returned p.modern) (p.after s) := by
    rw [← Completions.append_empty (returned _)]
    exact .step (p.level s) rfl .done
  have both := Completions.Flow.Listed.step front rfl back
  exact Completions.Flow.script_iff.mpr ⟨s,s,rfl,rfl,both.replay⟩

theorem Construct.driver (p : Construct) (prior : Constant) (s : Completions.State)
    {d r : Nat} (depth : 4 ≤ d) (rounds : 1 ≤ r) :
    (p.flow prior).run d r s = some (returned p.modern,p.after s) :=
  (p.flow prior).grows depth rounds _ _ _ (p.runs prior s)

end JsProof.JSCert.Typed.Invariant.Script.Comparison
