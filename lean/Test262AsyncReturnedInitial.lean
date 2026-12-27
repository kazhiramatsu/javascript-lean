import Test262AsyncReturnedPlan

/-!
The public wrapper has already installed a reaction on a pending promise before the native thenable job runs. No invocation happens in that job. Both paths converge before the user callback.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncReturned
open Values
def make (relay : Bool) (fn : Closure) (expected count : Datum) : Client :=
  ⟨.selected relay fn,expected,count⟩

def site (relay : Bool) (fn : Closure) : State :=
  let start := (Seed.selected relay fn).ready
  if relay then wrapper.delivered start functionResult else start

theorem through_wrapper (fn : Closure) (expected count : Datum) :
    wrapper.Valid (make true fn expected count) (Seed.selected true fn).ready functionResult :=
  ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩

theorem wrapper_suspended (fn : Closure) :
    let s := (Seed.selected true fn).ready.world.tasks
    s.lookup 0 = some (.pending [.reaction ⟨2,2⟩ continuation]) ∧
    s.lookup 1 = some (.settled functionResult) ∧
    s.queue = [wrapper.dispatch] := ⟨rfl,rfl,rfl⟩

theorem waiting (relay : Bool) (fn : Closure) :
    let first := site relay fn
    first.count = 0 ∧ first.result = none ∧
    first.world.tasks.lookup 0 = some (.settled functionResult) ∧
    first.world.tasks.queue = [entryJob relay] := by
  cases relay <;> exact ⟨rfl,rfl,rfl,rfl⟩

theorem action_at {c : Client} {s : State} {j : PromiseMethod.Job} {a : Action}
    (decoded : c.decode s j = some a) : c.handle s j = perform s a := by
  rw [Client.handle,decoded]; rfl

theorem decoded (relay : Bool) (fn : Closure) (expected count : Datum) (s : State) :
    (make relay fn expected count).decode s (entryJob relay) =
      some (.call ⟨target relay,target relay⟩ fn) := by cases relay <;> rfl

end JsProof.Test262.AsyncReturned
