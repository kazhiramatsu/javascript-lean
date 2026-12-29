import Test262BufferAttemptLex

/-!
The restricted receiver and argument syntax expands into ordered calls. The wrong
prototype, other objects and primitive receivers differ from a genuine detached block.
The two reentrant blocks declare independent lexical bindings.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BufferAttempt
open JsProof.Values JsProof.Objects JsProof.Objects.Buffers

open JsProof.Objects.Buffers.Attempt

open JsProof.Test262.Runtime (Lexeme Tokens)
open BufferSlots.Read (take options finish ascii)


def ctor (op : Operation) := if op.shared then "SharedArrayBuffer" else "ArrayBuffer"
def methodKey (op : Operation) := Key.string (ascii op.name)

def methodHeap (op : Operation) : Heap Unit :=
  ⟨[{properties := [(methodKey op,.data (.object 1) true false true)]},{}],()⟩

def inert : Calls Unit := fun _ _ _ h => (.typeError,h)

def builtin (op : Operation) :=
  get inert (methodHeap op) 0 (methodKey op) (.object 0) 1

def available (op : Operation) :=
  match builtin op with
  | some (.normal (.object 1),_) => true
  | _ => false

def extensible (op : Operation) :=
  match builtin op with
  | some (.normal (.object n),h) =>
    match Integrity.ordinary.extensible h n with
    | some (.normal true,_) => true
    | _ => false
  | _ => false

theorem intrinsic (op : Operation) :
    Get inert (methodHeap op) 0 (methodKey op) (.object 0) 1
      (.normal (.object 1),methodHeap op) ∧
    Reflection.Performed 0 inert (methodHeap op) 1 .extensible
      (.normal (flagValue true),methodHeap op) ∧
    available op = true ∧ extensible op = true := by
  refine ⟨get_iff.mpr ?_,Reflection.performed_iff.mp ?_,?_,?_⟩
  all_goals cases op with
    | move m => cases m <;> rfl
    | _ => rfl

inductive Scenario where
  | extensible
  | objects
  | primitives
  | other
  | fixed
  | detached
  | excessive
  | negative
  | hostile
  | reenter
  deriving Repr, DecidableEq, Lean.ToExpr

structure Program where
  op : Operation
  test : Scenario
  deriving Repr, DecidableEq, Lean.ToExpr

def Program.detachments (p : Program) : Nat :=
  match p.test with
  | .detached => 1
  | .reenter => 2
  | _ => 0

structure Case where
  receiver : Objects.Value
  data : Option Buffers.Slots
  argument : Argument
  expected : Status
  log : List Attempt.Event := []
  deriving Repr, DecidableEq, Lean.ToExpr

/-- Object 0 is the method owner. Objects 2 and 3 have no block.
Each call carrying a block uses its own object 4 in a fresh projection. -/
def Case.slots (c : Case) :=
  match c.receiver with
  | .object 4 => c.data
  | _ => none

def primitiveValues : List Objects.Value :=
  [.undef,.primitive .null,flagValue true,.primitive (.text []),.symbol 0,
   sizeValue 1,.primitive (.big 1)]

def absent (x : Objects.Value) : Case := ⟨x,none,.missing,.typeError,[]⟩

def receiver (b : Buffers.Slots) (arg : Argument) (expected : Status)
    (events : List Attempt.Event := []) : Case :=
  ⟨.object 4,some b,arg,expected,events⟩

def block (shared : Bool) (n : Nat) (limit : Option Nat) :=
  if shared then Buffers.Slots.shared n limit else Buffers.Slots.array n limit

def fixedSizes := [0,3,4,5]

def Program.calls (p : Program) : List Case :=
  let s := p.op.shared
  match p.test with
  | .extensible => []
  | .objects => [absent (.object 0),absent (.object 2),absent (.object 3)]
  | .primitives => primitiveValues.map absent
  | .other => [receiver (block (!s) 0 none) .missing .typeError]
  | .fixed => fixedSizes.map fun n =>
    receiver (block s 4 none) (.number (.ofNat n)) .typeError
  | .detached => [receiver (.detached none) .missing .typeError]
  | .negative => [receiver (block s 4 (some 4)) (.number (-1)) .rangeError]
  | .excessive =>
    if p.op.needsLimit then
      [receiver (block s 4 (some 4)) (.number 5) .rangeError]
    else [receiver (.array 0 none) (.number (Int.ofNat (2^53))) .rangeError]
  | .hostile =>
    [receiver (block s 0 (if p.op.needsLimit then some 4 else none)) .hostile .typeError
      [.valueOf,.toString]]
  | .reenter =>
    [receiver (.array 64 (some 1024)) (.hook true) .typeError [.valueOf,.detach,.called],
     receiver (.detached (some 1024)) (.hook false) .typeError [.valueOf,.called]]

theorem detached_inputs :
    (Buffers.Slots.array 1 none).detach = some (.detached none) ∧
    (Buffers.Slots.array 64 (some 1024)).detach = some (.detached (some 1024)) :=
  ⟨rfl,rfl⟩

end JsProof.Test262.BufferAttempt
