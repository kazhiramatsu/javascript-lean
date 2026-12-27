import Test262AsyncRejectSyntax
import Test262AsyncPromise
import ObjectAccess

/-!
ECMA-262 (16th edition), §§14.7.5.7, 15.5.5, 27.1.6.4 and 27.5.3.7.
A yielding async generator awaits the operand first. If a request fails,
neither yield* nor for-await reads done or value on a result object. A
rejected synchronous array element takes a different path through the
adapter's close-on-rejection reaction.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.AsyncReject
open Async (Outcome)

inductive Layer where
  | yieldValue
  | inner
  | bridge
  | outer (use : Use)
  deriving DecidableEq

structure Link where
  layer : Layer
  input : Nat
  output : Nat

inductive Event where
  | allocateReason (error : Bool)
  | enter
  | expressionThrew (reason : Async.Value)
  | next (which : Producer) (arguments : List Async.Value)
  | firstElement
  | assigned (slot : Nat) (reason : Async.Value)
  | readReturn
  | resumed (layer : Layer) (reason : Async.Value)
  | shift (layer : Layer)
  | readValue
  | secondElement

def Use.arguments : Use → List Async.Value
  | .loop => []
  | .delegate => [.scalar .undef]

-- The array iterator, %ArrayIteratorPrototype%, %IteratorPrototype% and
-- %Object.prototype% all lack return in a pristine realm. Other keys
-- are outside this single property projection.
def pristine : Objects.Heap Unit :=
  {nodes := [{prototype := some 1},{prototype := some 2},{prototype := some 3},{}],
   extra := ()}

def returnKey := Objects.Key.string [114,101,116,117,114,110]

def returnLookup (hooks : Objects.Calls Unit) :=
  Objects.get hooks pristine 0 returnKey (.object 0) 4

theorem return_absent (hooks : Objects.Calls Unit) :
    returnLookup hooks = some (.normal .undef,pristine) := rfl

def close (e : Async.Value) : Option Outcome := do
  let (.normal (.primitive .undef),_) ← returnLookup (fun _ _ _ h => (.typeError,h)) | none
  return .rejected e

theorem close_preserves (e : Async.Value) : close e = some (.rejected e) := rfl

end JsProof.Test262.AsyncReject
