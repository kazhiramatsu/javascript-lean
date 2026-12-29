import ObjectBufferMove
import ObjectStringConversion

/-!
ECMA-262 2025 OrdinaryToPrimitive with a Number hint, followed by ToNumber.
The receiver of the callback is the length object. Its valueOf may detach the
separate captured buffer before returning undefined. Unsupported hook calls have no run.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Objects.Buffers.Attempt
open JsProof.Values

inductive Argument where
  | missing
  | number (n : Int)
  | hostile
  | hook (detach : Bool)
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Event where
  | valueOf | toString | detach | called
  deriving Repr, DecidableEq, Lean.ToExpr

structure State where
  buffer : Slots
  log : List Event := []
  deriving Repr, DecidableEq, Lean.ToExpr

def Argument.value : Argument → Value
  | .missing => .undef
  | .number n => .primitive (.number (.ofInt n))
  | .hostile | .hook _ => .object 0

def Argument.object : Argument → Object
  | .hostile =>
    {properties := [(Conversion.toStringKey,.fresh (.object 2)),
                    (Conversion.valueOfKey,.fresh (.object 1))]}
  | .hook _ => {properties := [(Conversion.valueOfKey,.fresh (.object 1))]}
  | _ => {}

def heap (a : Argument) (b : Slots) : Heap State :=
  {nodes := [a.object,{},{},{},{}],extra := ⟨b,[]⟩}

def invoke (a : Argument) (h : Heap State) : Value → Value → List Value →
    Option (Outcome State Value)
  | .object 1,.object 0,[] =>
    match a with
    | .hostile => some (.normal (.object 3),
        {h with extra.log := h.extra.log ++ [.valueOf]})
    | .hook false => some (.normal .undef,
        {h with extra.log := h.extra.log ++ [.valueOf,.called]})
    | .hook true => do
      let next ← h.extra.buffer.detach
      return (.normal .undef,{h with extra := ⟨next,h.extra.log ++ [.valueOf,.detach,.called]⟩})
    | _ => none
  | .object 2,.object 0,[] =>
    match a with
    | .hostile => some (.normal (.object 4),{h with extra.log := h.extra.log ++ [.toString]})
    | _ => none
  | _,_,_ => none

def ops (a : Argument) : Strings.Ops State where
  codec := ⟨fun _ => none,fun _ => none,fun _ => none⟩
  toPrimitive := 0
  isRegExp := fun _ _ => none
  conversion := {
    get := fun h id key => get (fun _ _ _ t => (.typeError,t)) h id key (.object id) 2
    callable := fun _ fn => match fn with | .object 1 | .object 2 => true | _ => false
    call := invoke a }

def convert (b : Slots) (a : Argument) := Strings.toNumber (ops a) (heap a b) a.value

theorem converted {a b out} : convert b a = some out ↔
    Strings.Coerced (ops a) (heap a b) a.value .number (ops a).codec.asNumber out :=
  Strings.coerce_iff

theorem ordered (b : Slots) :
    convert b .hostile = some (.typeError,{heap .hostile b with
      extra := ⟨b,[.valueOf,.toString]⟩}) := by rfl

theorem reentered (n : Nat) (m : Option Nat) :
    convert (.array n m) (.hook true) = some (.normal .nan,
      {heap (.hook true) (.array n m) with
       extra := ⟨.detached m,[.valueOf,.detach,.called]⟩}) := by rfl

theorem already (m : Option Nat) :
    convert (.detached m) (.hook false) = some (.normal .nan,
      {heap (.hook false) (.detached m) with
       extra := ⟨.detached m,[.valueOf,.called]⟩}) := by rfl

end JsProof.Objects.Buffers.Attempt
