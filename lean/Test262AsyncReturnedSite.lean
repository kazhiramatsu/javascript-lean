import Test262AsyncReturnedInitial

/-!
Explicit snapshots avoid repeatedly normalizing the complete prefix. Each one is equal to the state obtained from the actual native operations, including the full event trace and every shadowed promise record.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncReturned
open Values
abbrev Table := List (Nat × Async.Promise PromiseMethod.Tag)

def awaitTag (id : Nat) (link : PromiseMethod.Link) : Async.Promise PromiseMethod.Tag :=
  .pending [.reaction ⟨id,id⟩ link]

def queued : Bool → Table
  | false => [(2,awaitTag 3 notify),(3,.pending []),(1,awaitTag 2 continuation),
      (2,.pending []),(1,.pending []),(0,.settled functionResult),(0,.pending [])]
  | true => [(5,.settled Async.unitResult),(0,.settled functionResult),(5,.pending []),
      (3,awaitTag 4 notify),(4,.pending []),(2,awaitTag 3 continuation),(3,.pending []),
      (0,awaitTag 2 continuation),(2,.pending []),(1,.settled functionResult),
      (1,.pending []),(0,.pending [])]

def prevClaims : Bool → List Nat
  | true => [6,5,0,1]
  | false => [0]

def snapshot (raw : State) (n pairs : Nat) (claimed : List Nat) (table : Table)
    (queue : List PromiseMethod.Job) (count : Nat) : State :=
  {world := {tasks := {fresh := n,table,queue}, nextPair := pairs, claimed, nextObject := 1,trace := raw.world.trace}, count}

def ready (relay : Bool) (fn : Closure) : State :=
  snapshot (site relay fn) (if relay then 6 else 4) (if relay then 7 else 4)
    (prevClaims relay) (queued relay) [entryJob relay] 0

theorem recorded_site (relay : Bool) (fn : Closure) : site relay fn = ready relay fn := by
  cases relay <;> rfl

def called (relay : Bool) (fn : Closure) (v : Datum) : State :=
  let id := target relay
  let cap : PromiseMethod.Pair := ⟨id,id⟩
  stateOf (((pop (ready relay fn)).enter cap).returnPromise cap (.scalar v))

theorem invocation (relay : Bool) (fn : Closure) (expected count v : Datum)
    (result : fn.invoke = .scalar v) :
    Step (make relay fn expected count) (site relay fn) (entryJob relay) (called relay fn v) := by
  refine ⟨(waiting relay fn).2.2.2,?_⟩
  rw [recorded_site,action_at (decoded relay fn expected count _),perform,State.call,result]
  apply state_of
  cases relay with
  | false => rfl
  | true => rfl

end JsProof.Test262.AsyncReturned
