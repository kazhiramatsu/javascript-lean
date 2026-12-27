import Test262AsyncGeneratorGetterSteps

/-!
A symbolic success bit determines only the current callback's result. Route.processed supplies the bit by evaluating the actual assertion sequence. The notification and terminal states are checked against the interpreter on both channels.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncGeneratorGetter
open PromiseMethod (World Job Pair Tag)

def answer (id : Nat) : Bool → Async.Value
  | true => Async.undef
  | false => .testError id

def output (id : Nat) : Bool → Async.Outcome
  | true => Async.unitResult
  | false => .rejected (.testError id)

def Route.recording (r : Route) (ok : Bool) : World :=
  let w := note (pop r.before).world r.tests
  {w with host := {w.host with checks := ok}}

theorem Route.actual (r : Route) :
    r.recording (passes r.tests) = note (pop r.before).world r.tests := by
  have good : (pop r.before).world.host.checks = true := r.inspection.2.2.1
  unfold recording note
  rw [good,Bool.true_and]

def Route.finishTests (r : Route) (ok : Bool) :=
  enact (r.recording ok)
    (r.before.client.record r.tests,[.call (pair r.way.target) (output r.way.target ok)])

theorem Route.processed (r : Route) :
    handle r.program (pop r.before) r.way.probe = r.finishTests (passes r.tests) := by
  rw [handle,r.decoded,finishTests,r.actual]
  change enact (pop r.before).world (r.before.client.observe r.way.target r.tests) = _
  unfold Client.observe enact
  dsimp only
  rw [asserted]
  cases passes r.tests <;> rfl

def committed (w : World) (id : Nat) (result : Async.Outcome) (listeners : List Tag) : World :=
  let t := (w.claim (pair id) result).log (.settle id result)
  {t with tasks := w.tasks.notify id listeners result}

def Route.notified (r : Route) (ok : Bool) : State :=
  let id := r.way.target
  let t := committed (r.recording ok) id (output id ok) [.reaction (pair (id+1)) terminal]
  ⟨t,r.before.client.record r.tests⟩

theorem Route.committed (r : Route) (ok : Bool) :
    r.finishTests ok = some (r.notified ok) := by
  obtain ⟨src,way,msg⟩ := r
  cases way <;> cases ok <;> rfl

def Route.last (r : Route) (ok : Bool) :=
  doneJob (r.way.target+1) (output r.way.target ok)

theorem Route.awaiting (r : Route) (ok : Bool) :
    (r.notified ok).world.tasks.queue = [r.last ok] := by
  obtain ⟨src,way,msg⟩ := r
  cases way <;> cases ok <;> rfl

def Route.endState (r : Route) (ok : Bool) : State :=
  let id := r.way.target
  let previous := pop (r.notified ok)
  let received := previous.world.log (.handler (id+1) (output id ok))
  let called := (received.log (.argumentCount 1)).report (answer id ok)
  ⟨AsyncGeneratorGetter.committed called (id+1) Async.unitResult [],previous.client⟩

theorem Route.reported (r : Route) (ok : Bool) :
    handle r.program (pop (r.notified ok)) (r.last ok) = some (r.endState ok) := by
  obtain ⟨src,way,msg⟩ := r
  cases way <;> cases ok <;> rfl

end JsProof.Test262.AsyncGeneratorGetter
