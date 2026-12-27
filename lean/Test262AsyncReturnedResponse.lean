import Test262AsyncReturnedMiddle

/-!
The second callback alone reads the count and checks the return value. Throwing here rejects its result promise and still queues the terminal observer.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncReturned
open Values

def checked (relay : Bool) (fn : Closure) (v : Datum) (decision : Verdict) :=
  let id := target relay + 1
  stateOf ((pop (readyForCheck relay fn v)).record ⟨id,id⟩ (.scalar v) decision)

theorem decoded_check (relay : Bool) (fn : Closure) (expected count v : Datum) :
    let c := make relay fn expected count
    c.decode (pop (readyForCheck relay fn v)) (secondJob relay v) =
      some (.record ⟨target relay + 1,target relay + 1⟩ (.scalar v)
        (c.judge (.scalar v) 1)) := by cases relay <;> rfl

theorem compared (relay : Bool) (fn : Closure) (expected count v : Datum) :
    let c := make relay fn expected count
    Step c (readyForCheck relay fn v) (secondJob relay v)
      (checked relay fn v (c.judge (.scalar v) 1)) := by
  refine ⟨rfl,?_⟩
  rw [action_at (decoded_check relay fn expected count v),perform]
  apply state_of
  cases (make relay fn expected count).judge (.scalar v) 1 <;> cases relay <;> rfl

theorem awaiting_host (relay : Bool) (fn : Closure) (v : Datum) (verdict : Verdict) :
    let s := checked relay fn v verdict
    s.world.host.reports = [] ∧ s.world.tasks.queue = [terminalJob relay verdict] ∧
    s.world.tasks.lookup (target relay + 1) = some (.settled verdict.outcome) ∧
    s.result = some (.scalar v) := by
  cases relay <;> cases verdict <;> exact ⟨rfl,rfl,rfl,rfl⟩

end JsProof.Test262.AsyncReturned
