import Test262AsyncPromise

/-!
ECMA-262 (2025) §§7.4.11 and 27.1.6. The three built-in adapter
operations use the same continuation. A synchronous failure to obtain
the value wrapper has no unwrap job. A rejected wrapper requires one.
The only thenables here are native promises, possibly with a poisoned
constructor. All reads and calls belong to the same pristine realm.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncFromSync
open Values (Text)

inductive Fault where
  | badResult
  | missingThrow
  | closeResult
  deriving Repr, DecidableEq, Lean.ToExpr

/-- saved and injected are two different user object identities. A protocol
    failure is a realm TypeError tagged by the rule which produced it. -/
inductive Payload where
  | undef
  | num (value : Nat)
  | text (units : Text)
  | saved
  | injected
  | fault (reason : Fault)
  | testError
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Result where
  | item (value : Payload) (done : Bool)
  | reject (reason : Payload)
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Op where
  | next
  | leave
  | raise
  deriving Repr, DecidableEq, Lean.ToExpr

def Op.closeOnRejection : Op → Bool
  | .leave => false
  | .next | .raise => true

structure Request where
  op : Op
  argument : Option Payload
  deriving Repr, DecidableEq, Lean.ToExpr

def Request.value (r : Request) := r.argument.getD .undef

inductive Wrapper where
  | plain (v : Payload)
  | argument
  | fulfilled (v : Payload)
  | rejected (reason : Payload)
  | poisoned (reason : Payload)
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Record where
  | doneThrows (reason : Payload)
  | valueThrows (done : Bool) (reason : Payload)
  | values (done : Bool) (v : Wrapper)
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Method where
  | absent
  | nullish
  | getThrows (reason : Payload)
  | callThrows (reason : Payload)
  | throwArgument
  | primitive
  | object (result : Record)
  deriving Repr, DecidableEq, Lean.ToExpr

structure Iterator where
  next : Method
  leave : Method := .absent
  raise : Method := .absent
  deriving Repr, DecidableEq, Lean.ToExpr

def Iterator.method (source : Iterator) : Op → Method
  | .next => source.next
  | .leave => source.leave
  | .raise => source.raise

inductive Wait where
  | wrapper (outcome : Result)
  | adapter (outcome : Result)
  | returnArgument (v : Payload)
  | returnBody (v : Payload)
  deriving Repr, DecidableEq

inductive Event where
  | get (op : Op)
  | call (r : Request)
  | readDone
  | readValue
  | promiseResolve (w : Wrapper)
  | close
  | pause (wait : Wait)
  deriving Repr, DecidableEq

structure Step where
  events : List Event
  result : Result
  deriving Repr, DecidableEq

def Step.prepend (xs : List Event) (step : Step) : Step :=
  ⟨xs ++ step.events,step.result⟩

/-- IteratorClose gets return, calls it without arguments and only checks
    that its normal result is an Object. It never reads done or value. -/
def cleanup : Method → List Event × Option Payload
  | .absent | .nullish => ([.close,.get .leave],none)
  | .getThrows e => ([.close,.get .leave],some e)
  | m =>
    let log := [Event.close,.get .leave,.call ⟨.leave,none⟩]
    match m with
    | .callThrows e => (log,some e)
    | .throwArgument => (log,some .undef)
    | .primitive => (log,some (.fault .closeResult))
    | _ => (log,none)

/-- missing throw uses NormalCompletion(empty). For a wrapped-value
    failure an existing ThrowCompletion has priority over close errors. -/
def close (method : Method) (pending : Option Payload) : Step :=
  let (log,failure) := cleanup method
  ⟨log,.reject (pending.getD (failure.getD (.fault .missingThrow)))⟩

def onFailure (iter : Iterator) (op : Op) (done : Bool) (e : Payload) : Step :=
  if !done && op.closeOnRejection then close iter.leave (some e) else ⟨[],.reject e⟩

def unwrap (iter : Iterator) (r : Request) (done : Bool) : Wrapper → Step
  | .poisoned e => onFailure iter r.op done e
  | .rejected e =>
    (onFailure iter r.op done e).prepend [.pause (.wrapper (.reject e))]
  | .plain v | .fulfilled v => ⟨[.pause (.wrapper (.item v done))],.item v done⟩
  | .argument => ⟨[.pause (.wrapper (.item r.value done))],.item r.value done⟩

def continuation (iter : Iterator) (r : Request) : Record → Step
  | .doneThrows e => ⟨[.readDone],.reject e⟩
  | .valueThrows _ e => ⟨[.readDone,.readValue],.reject e⟩
  | .values done v =>
    (unwrap iter r done v).prepend [.readDone,.readValue,.promiseResolve v]

def absent (iter : Iterator) (r : Request) : Step :=
  match r.op with
  | .leave => ⟨[],.item r.value true⟩
  | .raise => close iter.leave none
  | .next => ⟨[],.reject (.fault .badResult)⟩

def perform (iter : Iterator) (r : Request) : Method → Step
  | .absent | .nullish => absent iter r
  | .getThrows e => ⟨[],.reject e⟩
  | .callThrows e => ⟨[.call r],.reject e⟩
  | .throwArgument => ⟨[.call r],.reject r.value⟩
  | .primitive => ⟨[.call r],.reject (.fault .badResult)⟩
  | .object record => (continuation iter r record).prepend [.call r]

/-- next has been cached by GetIterator. The distinguished initial
    acquisition of next takes place once before the generator's first pull. -/
def adapter (iter : Iterator) (r : Request) : Step :=
  let step := perform iter r (iter.method r.op)
  match r.op with
  | .next => step
  | .leave | .raise => step.prepend [.get r.op]

end JsProof.Test262.AsyncFromSync
