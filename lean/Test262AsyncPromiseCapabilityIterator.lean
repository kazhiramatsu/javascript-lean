import Test262AsyncPromiseCapabilityConstructor

/-!
When the iterator is already done, empty all and allSettled call the supplied resolving function, while empty any raises a fresh AggregateError. A live element invokes the constructor's static resolve, which may throw before the first then. A close on an array iterator has no return callback.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromiseCapability
open PromiseMethod (Pair)

inductive Iterable where
  | empty
  | custom
  | singleton (n : Nat)
  deriving Repr

structure Cursor where
  position : Position
  returnMethod : Bool
  value : Option Async.Value
  deriving Repr

def advance : Iterable → Flow Cursor
  | .empty => do
    record (.arrayNext .done)
    return ⟨.done,false,none⟩
  | .custom => do
    record .acquire
    record (.next .done)
    return ⟨.done,true,none⟩
  | .singleton n => do
    record (.arrayNext .live)
    return ⟨.live,false,some (PromiseMethod.number n)⟩

def close (it : Cursor) : Flow Unit :=
  match it.position with
  | .done => pure ()
  | .live => record (.close it.returnMethod)

def aggregate : Flow Async.Value := do
  let error ← fresh false
  let errors ← fresh false
  record (.aggregate error errors)
  return error

def resultArray : Flow Async.Value := do
  let values ← fresh false
  record (.array values)
  return values

inductive Combinator where
  | all | allSettled | any
  deriving Repr

def perform (op : Combinator) (builder : Builder) (outer : Capability)
    (poison : Bool) (it : Cursor) : Flow (Completion Unit) := do
  match it.position,it.value with
  | .done,none =>
    match op with
    | .all | .allSettled => outer.resolve.invoke (← resultArray)
    | .any => return .abrupt (← aggregate)
  | .live,some value =>
    -- A call of promiseResolve is needed only when there is an element.
    if poison then return .abrupt (← fresh true)
    match ← resolveAs builder value with
    | .abrupt e => return .abrupt e
    | .normal _ => unavailable
  | _,_ => unavailable

def rejectOutcome (outer : Capability) (e : Async.Value) : Flow Unit := do
  let .normal () ← outer.reject.invoke e | unavailable
  return ()

def ifAbrupt (outer : Capability) (it : Cursor) : Completion Unit → Flow Unit
  | .normal () => pure ()
  | .abrupt e => do
    close it
    rejectOutcome outer e

def collect (op : Combinator) (builder : Builder) (poison : Bool)
    (iterable : Iterable) : Flow Pair := do
  let cap := (← snapshot).world.fresh
  let outer ← construct builder
  record (.resolveRead poison)
  let it ← advance iterable
  ifAbrupt outer it (← perform op builder outer poison it)
  return cap

def empty (settled poison : Bool) : Flow Pair := do
  let sentinel ← fresh true
  reserve "thrown" sentinel
  collect (if settled then .allSettled else .all) (.custom (.saved sentinel) false) poison .empty

def exhausted (replace : Bool) : Flow Pair :=
  collect .any (.custom .fresh replace) false .custom

def aborted (n : Nat) : Flow Pair := do
  let sentinel ← fresh true
  reserve "thrown" sentinel
  collect .any (.custom (.saved sentinel) false) false (.singleton n)

theorem finished_before_error (s : State) (hasReturn : Bool) :
    (close ⟨.done,hasReturn,none⟩).erase s = some ((),s) := rfl

theorem live_before_error (s : State) (hasReturn : Bool) (v : Async.Value) :
    (close ⟨.live,hasReturn,some v⟩).erase s =
      some ((),{s with actions := s.actions ++ [.close hasReturn]}) := rfl

theorem abrupt_after_done (s : State) (cap : Capability) (hasReturn : Bool) (e : Async.Value) :
    (ifAbrupt cap ⟨.done,hasReturn,none⟩ (.abrupt e)).erase s =
      (rejectOutcome cap e).erase s :=
  Flow.return_then _ _

end JsProof.Test262.AsyncPromiseCapability
