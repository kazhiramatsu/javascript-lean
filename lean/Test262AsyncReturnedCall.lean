import Test262AsyncReturnedInvoke

/-!
The closed callback table recognizes two user positions by their destination IDs. A rejection uses the missing handler on each of the first two links. Both terminal handlers are the actual $DONE handler. Native assimilation and forwarding retain the shared promise semantics.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncReturned
open PromiseMethod (World Link Job Pair)
open Async (Outcome)

inductive Verdict where
  | badValue | badCount | passed
  deriving Repr, DecidableEq

def Client.judge (c : Client) (v : Async.Value) (n : Nat) : Verdict :=
  if !v.same (.scalar c.expected) then .badValue
  else if !(PromiseMethod.number n).same (.scalar c.count) then .badCount else .passed

def observe (w : World) : Verdict → Outcome × World
  | .badValue => PromiseMethod.failed w
  | .badCount => PromiseMethod.failed (w.check true)
  | .passed => (Async.unitResult,(w.check true).check true)

def State.record (s : State) (cap : Pair) (v : Async.Value) (verdict : Verdict) :
    Option State := do
  let w := (s.world.log (.handler cap.dest (.fulfilled v))).log (.argumentCount 1)
  let (output,checked) := observe w verdict
  return {s with world := ← checked.attempt cap output,result := some v}

inductive Action where
  | call (cap : Pair) (fn : Closure)
  | record (cap : Pair) (value : Async.Value) (out : Verdict)
  | native (job : Job)

def Client.decode (c : Client) (s : State) (j : Job) : Option Action := do
  match j with
  | (.reaction cap (.thenPair (.callback []) .absent),.fulfilled v) =>
    if cap.dest = c.seed.firstId then
      guard (v = functionValue)
      return .call cap (← c.seed.implementation)
    guard (cap.dest = c.seed.firstId + 1)
    return .record cap v (c.judge v s.count)
  | _ => return .native j

def perform (s : State) : Action → Option State
  | .call cap fn => s.call cap fn
  | .record cap v verdict => s.record cap v verdict
  | .native j => s.apply j

def Client.handle (c : Client) (s : State) (j : Job) : Option State := do
  perform s (← c.decode s j)

def pop (s : State) := s.withWorld (PromiseMethod.pop s.world)

def Client.engine (c : Client) : Reactions.Engine State Job :=
  ⟨fun s => s.world.tasks.queue,pop,c.handle⟩

theorem checked_value {s t : State} {cap : Pair} {v : Async.Value} {verdict : Verdict}
    (h : s.record cap v verdict = some t) :
    t.count = s.count ∧ t.result = some v := by
  unfold State.record at h
  cases verdict <;> obtain ⟨_,_,h⟩ := Async.bind_some h <;> cases h <;> exact ⟨rfl,rfl⟩

end JsProof.Test262.AsyncReturned
