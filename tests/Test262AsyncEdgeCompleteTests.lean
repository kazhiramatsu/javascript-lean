import Test262AsyncHeadComplete
import Test262AsyncNullComplete

set_option backward.match.sparseCases false
namespace JsProof.Test262.AsyncEdge.Tests


theorem prefix_any_length (p : AsyncHead.Program) (safe : p.SafeInput) (xs : List Nat) (v : Nat)
    (h : p.values = xs ++ [v]) :
    p.driver.Passes ↔ p.expected = some v := by
  rw [(AsyncHead.complete safe).1,h,AsyncHead.last_written]
  exact Eq.comm

theorem no_elements (p : AsyncHead.Program) (safe : p.SafeInput) (h : p.values = []) :
    p.check = true ↔ p.expected = none := by
  rw [(AsyncHead.complete safe).2,h]
  exact Eq.comm

theorem mismatch_finishes (p : AsyncHead.Program) (safe : p.SafeInput)
    (mismatch : p.values.getLast? ≠ p.expected) :
    ¬ p.driver.Passes ∧ ∃ w, p.driver.run p.budget = some w ∧
      w.data.phase = .reported (.testError 0) ∧ w.tasks.unhandled = [] := by
  obtain ⟨s,data,_,handled,run⟩ := (AsyncHead.total p).exact
  refine ⟨fun ok => mismatch ((AsyncHead.complete safe).1.mp ok),
    s,(run p.budget).mpr (Nat.le_refl _),?_,handled⟩
  have notSame := mt (same_iff safe.2.1 safe.2.2.1).mp mismatch
  rw [data,AsyncHead.final,AsyncHead.answer,AsyncHead.assertion,ite_eq_right notSame]
  rfl

theorem head_budget (p : AsyncHead.Program) (fuel : Nat) :
    (∃ w, p.driver.run fuel = some w) ↔ p.values.length * 2 + 4 ≤ fuel :=
  (AsyncHead.total p).budget fuel

theorem null_budget (p : AsyncNull.Program) (fuel : Nat) :
    (∃ w, p.driver.run fuel = some w) ↔ 2 ≤ fuel :=
  (AsyncNull.total p).budget fuel

theorem throw_in_getter (p : AsyncNull.Program) (throws : p.getter = .raises) :
    ¬ p.driver.Passes ∧ ∃ w, p.driver.run 2 = some w ∧
      w.data = .notified (AsyncNull.summary p) (.testError 9) ∧ w.tasks.unhandled = [] := by
  obtain ⟨s,data,_,handled,run⟩ := (AsyncNull.total p).exact
  rw [AsyncNull.terminal,AsyncNull.abrupt throws] at data
  have finished := (run 2).mpr (Nat.le_refl _)
  refine ⟨Driver.refute finished ?_,s,finished,data,handled⟩
  intro valid
  have accepted := valid.1
  rw [data] at accepted
  cases accepted

theorem non_callable (p : AsyncNull.Program) (flag : p.getter = .flag) :
    ¬ p.driver.Passes ∧ ∃ w, p.driver.run 2 = some w ∧
      w.data = .notified (AsyncNull.summary p) (.object 10) ∧ w.tasks.unhandled = [] := by
  obtain ⟨s,data,_,handled,run⟩ := (AsyncNull.total p).exact
  rw [AsyncNull.terminal,AsyncNull.non_callable flag] at data
  have finished := (run 2).mpr (Nat.le_refl _)
  refine ⟨Driver.refute finished ?_,s,finished,data,handled⟩
  intro valid
  have accepted := valid.1
  rw [data] at accepted
  cases accepted

end JsProof.Test262.AsyncEdge.Tests

#print axioms JsProof.Test262.AsyncEdge.Drains
#print axioms JsProof.Test262.AsyncEdge.Total
#print axioms JsProof.Test262.AsyncEdge.Drains.idle
#print axioms JsProof.Test262.AsyncEdge.Drains.next
#print axioms JsProof.Test262.AsyncEdge.Total.exact
#print axioms JsProof.Test262.AsyncEdge.Total.budget
#print axioms JsProof.Test262.AsyncEdge.Total.check_iff
#print axioms JsProof.Test262.AsyncEdge.Total.passes_iff
#print axioms JsProof.Test262.AsyncEdge.allowed
#print axioms JsProof.Test262.AsyncEdge.settled
#print axioms JsProof.Test262.AsyncEdge.delivered
#print axioms JsProof.Test262.AsyncNull.first
#print axioms JsProof.Test262.AsyncNull.middle
#print axioms JsProof.Test262.AsyncNull.terminal
#print axioms JsProof.Test262.AsyncNull.last
#print axioms JsProof.Test262.AsyncNull.initial_state
#print axioms JsProof.Test262.AsyncNull.supported
#print axioms JsProof.Test262.AsyncNull.next_state
#print axioms JsProof.Test262.AsyncNull.helper_step
#print axioms JsProof.Test262.AsyncNull.terminal_state
#print axioms JsProof.Test262.AsyncNull.handled
#print axioms JsProof.Test262.AsyncNull.total
#print axioms JsProof.Test262.AsyncNull.Matches
#print axioms JsProof.Test262.AsyncNull.acceptance_iff
#print axioms JsProof.Test262.AsyncNull.complete
#print axioms JsProof.Test262.AsyncNull.from_matches
#print axioms JsProof.Test262.AsyncHead.Tasks
#print axioms JsProof.Test262.AsyncHead.itemResult
#print axioms JsProof.Test262.AsyncHead.item_supported
#print axioms JsProof.Test262.AsyncHead.wrapper
#print axioms JsProof.Test262.AsyncHead.subscribed
#print axioms JsProof.Test262.AsyncHead.arm
#print axioms JsProof.Test262.AsyncHead.ready_wrapper
#print axioms JsProof.Test262.AsyncHead.ready_adapter
#print axioms JsProof.Test262.AsyncHead.pull_armed
#print axioms JsProof.Test262.AsyncHead.existing
#print axioms JsProof.Test262.AsyncHead.Watching
#print axioms JsProof.Test262.AsyncHead.Armed
#print axioms JsProof.Test262.AsyncHead.arm_fresh
#print axioms JsProof.Test262.AsyncHead.clear
#print axioms JsProof.Test262.AsyncHead.Watching.clear
#print axioms JsProof.Test262.AsyncHead.Armed.resuming
#print axioms JsProof.Test262.AsyncHead.answer
#print axioms JsProof.Test262.AsyncHead.answer_supported
#print axioms JsProof.Test262.AsyncHead.inspectQueue
#print axioms JsProof.Test262.AsyncHead.hostQueue
#print axioms JsProof.Test262.AsyncHead.lastQueue
#print axioms JsProof.Test262.AsyncHead.checked
#print axioms JsProof.Test262.AsyncHead.informing
#print axioms JsProof.Test262.AsyncHead.final
#print axioms JsProof.Test262.AsyncHead.checking
#print axioms JsProof.Test262.AsyncHead.reporting
#print axioms JsProof.Test262.AsyncHead.completed
#print axioms JsProof.Test262.AsyncHead.user_job
#print axioms JsProof.Test262.AsyncHead.to_host
#print axioms JsProof.Test262.AsyncHead.host_job
#print axioms JsProof.Test262.AsyncHead.no_orphans
#print axioms JsProof.Test262.AsyncHead.finish
#print axioms JsProof.Test262.AsyncHead.acceptance_iff
#print axioms JsProof.Test262.AsyncHead.startTable
#print axioms JsProof.Test262.AsyncHead.waiting
#print axioms JsProof.Test262.AsyncHead.resumeQueue
#print axioms JsProof.Test262.AsyncHead.taking
#print axioms JsProof.Test262.AsyncHead.nextWaiting
#print axioms JsProof.Test262.AsyncHead.initial_armed
#print axioms JsProof.Test262.AsyncHead.launched
#print axioms JsProof.Test262.AsyncHead.unwrap_job
#print axioms JsProof.Test262.AsyncHead.advance_job
#print axioms JsProof.Test262.AsyncHead.end_job
#print axioms JsProof.Test262.AsyncHead.drain
#print axioms JsProof.Test262.AsyncHead.total
#print axioms JsProof.Test262.AsyncHead.complete
#print axioms JsProof.Test262.AsyncHead.from_last
#print axioms JsProof.Test262.AsyncEdge.Tests.prefix_any_length
#print axioms JsProof.Test262.AsyncEdge.Tests.no_elements
#print axioms JsProof.Test262.AsyncEdge.Tests.mismatch_finishes
#print axioms JsProof.Test262.AsyncEdge.Tests.head_budget
#print axioms JsProof.Test262.AsyncEdge.Tests.null_budget
#print axioms JsProof.Test262.AsyncEdge.Tests.throw_in_getter
#print axioms JsProof.Test262.AsyncEdge.Tests.non_callable
