import JPreservationBridgeSwitchShell

/-! Derive the exact modern branch log and completion from Listed.
    All selected arms are visited in order until the first transfer.
    An empty final payload becomes undefined before leaving the switch. -/
namespace JsProof.JSCert.Typed.Invariant.Script.Comparison.Cases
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

open JsProof.Test262.Completions (Completion Exit Event returned)
open JsProof.Test262.Completions.Flow (driver)
open Series (Plan)
variable {cfg : Input} {st : St} {cx : Ctx}
open Posted (Jump)
open Statements (Component Grammar Law Linked)
open Switch (Exact)
open JsProof.Test262.Completions.Flow (evaluation_grows)
open Completions.Flow (clause dispatch_iff)
open Posted (logging)

theorem visited (xs : Path) (s : Completions.State) :
    Listed (clause (evaluate 1 3)) (clauses xs) s (selected xs).completion
      (logging s (log xs)) := by
  induction xs generalizing s with
  | nil =>
    rw [log,show logging s [] = s from by simp [logging]]
    exact .done
  | cons x xs ih =>
    have here := x.2.runs (s.emit (.branch x.1))
    rw [log,selected]
    change Listed _ ((x.1,Statement.block x.2.items) :: clauses xs) _ _ _
    by_cases normal : x.2.mark.mode = .ordinary
    · have go : x.2.mark.completion.kind = .normal := by
        rw [Mark.completion,normal]
        rfl
      rw [ite_eq_left normal,Mark.append]
      have eq : logging s (.branch x.1 :: log xs) =
          logging (s.emit (.branch x.1)) (log xs) := by simp [logging,Completions.State.emit]
      rw [eq]
      exact .step here go (ih _)
    · have stop : x.2.mark.completion.kind ≠ .normal := by
        rw [Mark.completion]
        cases h : x.2.mark.mode
        · exact False.elim (normal h)
        · intro e; cases e
        · intro e; cases e
      rw [ite_eq_right normal,Mark.skip _ _ normal]
      exact .exit here stop

def Mark.current (m : Mark) := m.completion.withUndefined.finishBreak

theorem Mark.value_now (m : Mark) : m.current.asValue = m.value.getD .undef := by
  obtain ⟨k,v,_⟩ := m
  cases k <;> cases v <;> rfl

theorem Mark.proceed (m : Mark) : m.current.proceed [] = true := by
  obtain ⟨k,v,_⟩ := m
  cases k <;> cases v <;> rfl

theorem Mark.done_now (m : Mark) (safe : m.mode ≠ .more) :
    m.current = returned (m.value.getD .undef) := by
  obtain ⟨k,v,_⟩ := m
  cases k <;> cases v <;> first | rfl | exact False.elim (safe rfl)

variable {p : Layout} {w : Bool}

theorem Valid.run (h : Valid cfg p) (s : Completions.State) :
    evaluate 1 4 p.statement s =
      some ((Cases.selected p.modern).current,logging s (log p.modern)) := by
  change Completions.Flow.dispatch (evaluate 1 3) p.key.value (clauses p.branches) s = _
  apply dispatch_iff.mpr
  rw [h.selected]
  exact ⟨_,visited p.modern s,rfl⟩

theorem Valid.loop_run (h : Valid cfg p) (s : Completions.State) :
    evaluate 1 6 p.inLoop s =
      some (returned ((Cases.selected p.modern).value.getD .undef),
        logging s (log p.modern ++ [.test false])) := by
  let m := Cases.selected p.modern
  have list : Listed (evaluate 1 4) [p.statement] s m.current (logging s (log p.modern)) := by
    by_cases normal : m.current.kind = .normal
    · rw [← Completions.append_empty m.current]
      exact .step (h.run s) normal .done
    · exact .exit (h.run s) normal
  have body : evaluate 1 5 (.block [p.statement]) s =
      some (m.current,logging s (log p.modern)) := list.replay
  have eq := Completions.Flow.once_resume (labels := []) body m.proceed
  rw [m.value_now] at eq
  have more : logging s (log p.modern ++ [.test false]) =
      (logging s (log p.modern)).emit (.test false) := by
    simp [logging,Completions.State.emit]
  rw [more]
  exact eq

theorem Valid.law (h : Valid cfg p) (bridge : Projects (Execution.Derives cfg)) (safe : p.eligible w) :
    Law cfg (p.component w) := by
  refine ⟨?_,?_,?_,fun hs hc => h.legacy safe ⟨bridge,hs,hc⟩,?_⟩
  · cases w
    · exact h.raw.1
    · exact h.raw_loop.1
  · cases w
    · exact h.raw.2
    · exact h.raw_loop.2
  · intro strict
    cases w
    · exact h.info strict
    · exact h.loop_info strict
  intro s
  cases w
  · have step := h.run s
    rw [Mark.done_now _ (safe.resolve_left (by decide)).2.1] at step
    exact evaluation_grows (by decide : 4 ≤ 23) (by decide : 1 ≤ 8) _ _ _ _ step
  · exact evaluation_grows (by decide : 6 ≤ 23) (by decide : 1 ≤ 8) _ _ _ _ (h.loop_run s)

end JsProof.JSCert.Typed.Invariant.Script.Comparison.Cases
