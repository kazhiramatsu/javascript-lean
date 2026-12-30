import Test262AggregateIterDispatch

/-!
Capture the exact phase, stopping point and effect prefix of each failing iterator instruction. Getting an object-valued non-callable next succeeds. Calling it fails at advance. Test262Error is identified by an inherited same-realm constructor on a fresh instance.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AggregateIter
open JsProof.Values JsProof.Objects
open GlobalVisibility (ascii varKey)
open ErrorRender (text)
open ErrorCause (hidden)
open Assignment.Closing (Hooks)
open Keyed.Constructor (Reason nextKey doneKey valueKey)

def Failure.user : Failure → Bool
  | .methodGetThrows | .methodThrows | .nextGetThrows | .nextThrows | .doneThrows => true
  | _ => false

def Failure.phase : Failure → Spread.Access
  | .methodGetThrows | .methodNotCallable => .method
  | .methodThrows | .methodUndef | .methodText _ => .iterator
  | .nextGetThrows => .capture
  | .doneThrows => .done
  | _ => .advance

def Failure.events : Failure → List Op
  | .methodGetThrows | .methodNotCallable => [.getter]
  | .methodThrows | .methodUndef | .methodText _ => [.iterator]
  | .nextGetThrows | .nextNotCallable => [.iterator,.nextGetter]
  | .doneThrows => [.iterator,.next,.doneGetter]
  | _ => [.iterator,.next]

def Failure.start (f : Failure) := started (.failure f)
def Failure.steps (f : Failure) := Iteration.operations (hooks (.failure f)) true root symbol

def Failure.receipt (f : Failure) : Receipt Memory :=
  (Spread.expand f.steps f.start 1).getD ⟨.exhausted,f.start,[]⟩

def Failure.heap (f : Failure) := f.receipt.state
def Failure.thrown (f : Failure) := f.heap.nodes.length - 1
def Failure.reason (f : Failure) : Reason :=
  if f.user then .thrown (.object f.thrown) else .typeError

theorem Failure.executed (f : Failure) :
    Spread.expand f.steps f.start 1 = some f.receipt ∧
    f.receipt.exit = .abrupt f.phase (some f.reason) ∧
    f.receipt.items = [] := by
  cases f <;> exact ⟨rfl,rfl,rfl⟩

theorem Failure.effects (f : Failure) :
    f.heap.extra.calls = f.events ∧ f.heap.extra.unsupported = false ∧
    f.heap.extra.values = [] ∧ f.heap.node firstId = some (ErrorRender.make proto none) ∧
    f.heap.node ctor = some constructor := by
  cases f <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem Failure.constructor (f : Failure) (yes : f.user = true) :
    f.start.node f.thrown = none ∧ f.heap.node f.thrown = some (ErrorAbrupt.testError []) ∧
    Get (dispatch (.failure f)) f.heap f.thrown (varKey "constructor") (.object f.thrown) 2
      (.normal (.object ErrorAbrupt.testCtor),f.heap) := by
  cases f <;> first | cases yes; exact ⟨rfl,rfl,get_iff.mpr rfl⟩ | cases yes

theorem Failure.complete (f : Failure) :
    Consumed (hooks (.failure f)) root symbol arrayRoot firstId f.start (f.reason.completion,f.heap) ∧
    run (.failure f) 1 = some (f.reason.completion,f.heap) := by
  obtain ⟨ran,stopped,_⟩ := f.executed
  refine ⟨no_publication (Spread.expand_sound ran) stopped _ _,run_iff.mpr ?_⟩
  refine .normal (ErrorAbrupt.absent _ _ _) (.normal (ErrorCause.install_iff.mp rfl) ?_)
  refine Assign.bind_some_iff.mpr ⟨_,ran,finish_iff.mpr ?_⟩
  unfold Finished
  rw [stopped];rfl

def Recorded (f : Failure) (expectsUser : Bool) : Prop :=
  run (.failure f) 1 = some (f.reason.completion,f.heap) ∧
  f.heap.extra.unsupported = false ∧ f.heap.extra.calls = f.events ∧
  f.heap.node firstId = some (ErrorRender.make proto none) ∧
  if expectsUser then
    ∃ i, f.reason = .thrown (.object i) ∧ f.start.node i = none ∧
      Get (dispatch (.failure f)) f.heap i (varKey "constructor") (.object i) 2
        (.normal (.object ErrorAbrupt.testCtor),f.heap)
  else f.reason = .typeError

theorem failure_iff (f : Failure) (e : Bool) : f.user = e ↔ Recorded f e := by
  constructor
  · rintro rfl
    refine ⟨f.complete.2,f.effects.2.1,f.effects.1,f.effects.2.2.2.1,?_⟩
    split
    next yes =>
      have made := f.constructor yes
      exact ⟨_,ite_eq_left yes,made.1,made.2.2⟩
    next no => exact ite_eq_right no
  · rintro ⟨_,_,_,_,last⟩
    cases e with
    | false =>
      cases yes : f.user with
      | false => rfl
      | true =>
        change f.reason = .typeError at last
        rw [Failure.reason,yes] at last; cases last
    | true =>
      obtain ⟨i,err,_⟩ := last
      cases yes : f.user with
      | true => rfl
      | false => rw [Failure.reason,yes] at err; cases err

end JsProof.Test262.AggregateIter
