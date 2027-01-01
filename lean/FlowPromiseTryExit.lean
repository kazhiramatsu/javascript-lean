import FlowPromiseTryProbe
import FlowLinearObserve

/-!
Keep host reporting separate from the core verdict. This also permits
a second end condition for a documented unhandled rejection, without
weakening the normal condition or changing a single program operation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.PromiseTryComposition
open PromiseTry
open Flow.Linear (effect machine expansion fetch insist store)
open Flow.Linear.Trials (run)

def conditions (unhandled : State → Bool) : List (State → Bool) :=
  [fun s => s.world.tasks.queue.isEmpty,unhandled,fun s => s.world.host.reports.isEmpty,
    fun s => s.world.host.checks,fun s => !s.world.host.trace.isEmpty]

def exit (op : Code Bool) (unhandled : State → Bool) : Code Unit :=
  op.bind fun ok =>
    if ok then Flow.Linear.observe (conditions unhandled) (.done ())
    else .blocked "failed assertion"

theorem exit_iff {op : Code Bool} {unhandled : State → Bool} {s t : State} :
    Flow.VM.Trace expansion (Flow.VM.start (exit op unhandled) s)
      (Flow.VM.start (.done ()) t) ↔
      effect op s = some (true,t) ∧ (conditions unhandled).all (· t) = true := by
  rw [Flow.VM.execution_iff,exit,Flow.Linear.joined]
  constructor
  · rintro ⟨b,u,ran,checked⟩
    cases b with
    | false => cases checked
    | true =>
      rw [ite_eq_left rfl,Flow.Linear.observe_iff,Flow.Runs.done_iff] at checked
      cases checked.2.2
      exact ⟨ran,checked.1⟩
  · rintro ⟨ran,checked⟩
    exact ⟨true,t,ran,Flow.Linear.observe_iff.mpr ⟨checked,.done⟩⟩

def normal (op : Code Bool) : Code Unit :=
  exit op (fun s => s.world.tasks.unhandled.isEmpty)

theorem normal_iff {op : Code Bool} {s t : State} :
    Flow.VM.Trace expansion (Flow.VM.start (normal op) s) (Flow.VM.start (.done ()) t) ↔
      effect op s = some (true,t) ∧ t.Normal := by
  rw [normal,exit_iff,← State.normal_iff,State.complete,conditions]
  simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_assoc]

end JsProof.Test262.PromiseTryComposition
