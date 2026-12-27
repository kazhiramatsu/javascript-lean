import Test262AsyncDelegateProcess
import Test262AsyncEdgeValue

/-!
The client checks the first result synchronously inside its reaction.
Only the successful rejection handler requests another result. The
completed generator answers that request without executing the body.
A missing reject handler propagates the original reason.
-/
set_option backward.match.sparseCases false
namespace JsProof.Test262.AsyncDelegate
open Async (Outcome unitResult)

structure Cell where
  done : Bool
  value : Async.Value
  deriving DecidableEq

def completeCell := Cell.mk true Async.undef

def nextCompleted (frame : Frame) : Option (Cell × Frame) := do
  guard (frame.status = .completed)
  return (completeCell,frame)

theorem completed_again (frame : Frame) (done : frame.status = .completed) :
    nextCompleted frame = some (completeCell,frame) := by
  rw [nextCompleted,AsyncEdge.allowed done]
  rfl

inductive Assertion where
  | counter (actual expected : Nat)
  | isReason (e : Fault)
  | constructorType (e : Fault)
  | number (actual : Async.Value) (expected : Nat)
  | done (actual expected : Bool)
  | undefinedValue (actual : Async.Value)
  deriving DecidableEq

def Assertion.holds : Assertion → Bool
  | .counter n m => (AsyncEdge.value (some n)).same (AsyncEdge.value (some m))
  | .isReason e => e.error.same Fault.reason.error
  | .constructorType e => decide (e = .typeError)
  | .number v n => v.same (AsyncEdge.value (some n))
  | .done a b => decide (a = b)
  | .undefinedValue v => v.same Async.undef

def rejection (kind : Expected) (calls : Option Nat) (e : Fault) (actual : Nat) :
    List Assertion :=
  let first : Assertion := match kind with
    | .typeError => .constructorType e
    | .reason => .isReason e
  first :: (if first.holds then calls.toList.map (fun n => .counter actual n) else [])

def fulfillment (cell : Cell) (n : Nat) : List Assertion :=
  let first := Assertion.number cell.value n
  if first.holds then [first,.done cell.done false] else [first]

def secondChecks (cell : Cell) : List Assertion :=
  let first := Assertion.done cell.done true
  if first.holds then [first,.undefinedValue cell.value] else [first]

inductive Route where
  | success
  | propagated (error : Fault)
  | failed
  | caught
  | retry
  deriving DecidableEq

def rejectedAssertion := Outcome.rejected (.testError 18)
def Route.output : Route → Outcome
  | .success | .retry => unitResult
  | .propagated e => .rejected e.error
  | .failed | .caught => rejectedAssertion

def Route.notification : Route → Async.Value
  | .success | .retry => Async.undef
  | .propagated e => e.error
  | .failed | .caught => .testError 18

structure Client where
  first : List Assertion
  second : List Assertion
  route : Route
  deriving DecidableEq

def observeRequest (which : Observer) (count : Nat) (f : Frame) : Answer → Option Client
  | .failed e => do
    match which with
    | .yieldValue _ => return ⟨[],[],.propagated e⟩
    | .reject kind calls =>
      let first := rejection kind calls e count
      if !first.all Assertion.holds then return ⟨first,[],.caught⟩
      let (cell,_) ← nextCompleted f
      return ⟨first,secondChecks cell,.retry⟩
  | .yielded n =>
    match which with
    | .reject _ _ => some ⟨[],[],.caught⟩
    | .yieldValue m =>
      let first := fulfillment ⟨false,.scalar (.number n)⟩ m
      some ⟨first,[],if first.all Assertion.holds then .success else .failed⟩

def statusAfter (o : Origin) (t : Process) : Frame :=
  {o.running with status := t.answer.status}

def client (p : Program) (o : Origin) (t : Process) :=
  observeRequest p.observer t.final.extra.calls (statusAfter o t) t.answer

def syncCheck (p : Program) (o : Origin) : Bool :=
  (Assertion.counter o.running.count p.expectedCount).holds &&
    recheck p.form o.running.selected.checked

def Good (c : Client) : Prop := c.route = .success ∨ c.route = .retry

instance (c : Client) : Decidable (Good c) := by unfold Good; infer_instance

def Matches (which : Observer) (t : Process) : Prop :=
  match which,t.answer with
  | .reject kind calls,.failed e =>
    (rejection kind calls e t.final.extra.calls).all Assertion.holds = true
  | .yieldValue m,.yielded n =>
    (fulfillment ⟨false,.scalar (.number n)⟩ m).all Assertion.holds = true
  | _,_ => False

theorem only_success (c : Client) : c.route.notification = Async.undef ↔ Good c := by
  cases c with
  | mk first second r =>
    cases r with
    | success => exact ⟨fun _ => .inl rfl,fun _ => rfl⟩
    | retry => exact ⟨fun _ => .inr rfl,fun _ => rfl⟩
    | failed | caught =>
      constructor
      · intro h; cases h
      · rintro (h|h) <;> cases h
    | propagated e =>
      constructor
      · intro h; cases e <;> cases h
      · rintro (h|h) <;> cases h

theorem second_unchanged {o : Origin} {t : Process} {e : Fault}
    (rejected : t.answer = .failed e) :
    nextCompleted (statusAfter o t) = some (completeCell,statusAfter o t) :=
  completed_again _ (by rw [statusAfter,rejected]; rfl)

end JsProof.Test262.AsyncDelegate
