import ObjectDataViewIndex
import ObjectBufferSlots
import ObjectStringConversion

/-!
ECMA-262 (2025) §§25.1.4.1 and 25.2.3.1. Project only the keys reachable
from the admitted argument and prototype expressions. Keep the same heap across
numeric conversion and all later Get operations, including thrown object identities.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Objects.Buffers.Build
open JsProof.Values

inductive Atom where
  | primitive (value : Datum)
  | symbol
  | valueOf (n : Nat)
  | toString (n : Nat)
  | throwing
  | nonPrimitive
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Options where
  | omitted
  | primitive (v : Datum)
  | symbol
  | empty
  | field (x : Atom)
  | poisoned
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Target where
  | absent
  | intrinsic
  | object
  | primitive (x : Objects.Value)
  | returnsArray
  | throwsTest
  | throwsDummy
  deriving Repr, DecidableEq, Lean.ToExpr

structure Request where
  shared : Bool
  target : Target := .intrinsic
  length : Atom := .primitive .undef
  options : Options := .omitted
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Event where
  | valueOf | toString | inherited
  | getMax | callMax
  | getPrototype | callPrototype
  | allocate (size : Nat) (limit : Option Nat)
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Error where
  | range | type | thrown (value : Value)
  deriving Repr, DecidableEq, Lean.ToExpr

abbrev State := Heap (List Event)
abbrev Step (α : Type) := Except Error α × State

def mark (s : State) (e : Event) : State := {s with extra := s.extra ++ [e]}

def Atom.value (i : ObjectId) : Atom → Value
  | .primitive x => .primitive x
  | .symbol => .symbol 1
  | _ => .object i

def Atom.object : Atom → Object
  | .valueOf _ | .throwing =>
    {prototype := some 5,properties := [(Conversion.valueOfKey,.fresh (.object 9))]}
  | .toString _ =>
    {prototype := some 5,properties := [(Conversion.toStringKey,.fresh (.object 10))]}
  | .nonPrimitive =>
    {prototype := some 5,properties := [(Conversion.toStringKey,.fresh (.object 10)),
                                        (Conversion.valueOfKey,.fresh (.object 9))]}
  | _ => {}

def Options.value : Options → Value
  | .omitted => .undef
  | .symbol => .symbol 2
  | .primitive v => .primitive v
  | _ => .object 2

def Options.argument : Options → Atom
  | .field x => x
  | _ => .primitive .undef

def maxKey := Key.string [109,97,120,66,121,116,101,76,101,110,103,116,104]
def protoKey := Key.string [112,114,111,116,111,116,121,112,101]

def Options.object : Options → Object
  | .field x => {prototype := some 5,properties := [(maxKey,.fresh (x.value 1))]}
  | .poisoned => {prototype := some 5,properties := [(maxKey,.accessor (some 7) none true true)]}
  | _ => {prototype := some 5}

def Target.desc : Target → Descriptor
  | .absent | .intrinsic => .data (.object 4) false false false
  | .object => .data (.object 5) false false false
  | .primitive v => .data v true false false
  | .returnsArray | .throwsTest | .throwsDummy => .accessor (some 8) none false false

def setup (r : Request) : State :=
  ⟨[r.length.object,r.options.argument.object,r.options.object,
    {properties := [(protoKey,r.target.desc)]},{},
    {properties := [(Conversion.valueOfKey,.data (.object 11) true false true)]},
    {},{},{},{},{},{},{},{},{},{}],[]⟩

def testError := Value.object 14
def dummyError := Value.object 15

def getter (r : Request) : Calls (List Event)
  | 7,.object 2,[],s => (.throwValue testError,mark s .callMax)
  | 8,.object 3,[],s =>
    let u := mark s .callPrototype
    match r.target with
    | .returnsArray => (.normal (.object 6),u)
    | .throwsTest => (.throwValue testError,u)
    | .throwsDummy => (.throwValue dummyError,u)
    | _ => (.typeError,u)
  | _,_,_,s => (.typeError,s)

def callAtom (a : Atom) (s : State) (self : ObjectId) : ObjectId → Option (Outcome (List Event) Value)
  | 9 =>
    match a with
    | .valueOf n => some (.normal (.primitive (.number (.ofNat n))),mark s .valueOf)
    | .nonPrimitive => some (.normal (.object 12),mark s .valueOf)
    | .throwing => some (.throwValue testError,mark s .valueOf)
    | _ => none
  | 10 =>
    match a with
    | .toString n => some (.normal (.primitive (.number (.ofNat n))),mark s .toString)
    | .nonPrimitive => some (.normal (.object 13),mark s .toString)
    | _ => none
  | 11 => some (.normal (.object self),mark s .inherited)
  | _ => none

def callback (r : Request) (s : State) : Value → Value → List Value → Option (Outcome (List Event) Value)
  | .object fn,.object 0,[] => callAtom r.length s 0 fn
  | .object fn,.object 1,[] => callAtom r.options.argument s 1 fn
  | _,_,_ => none

def asNumeric : Text → Option Number
  | [] | [48] => some .posZero
  | [49] => some (.ofNat 1)
  | _ => none

def ops (r : Request) : Strings.Ops (List Event) where
  codec := ⟨fun _ => none,fun _ => none,asNumeric⟩
  toPrimitive := 0
  isRegExp := fun _ _ => none
  conversion := {
    get := fun h id k => get (getter r) h id k (.object id) 3
    callable := fun _ fn => match fn with | .object 9 | .object 10 | .object 11 => true | _ => false
    call := callback r }

def number (r : Request) (v : Value) (h : State) := Strings.toNumber (ops r) h v

theorem number_iff {r v h out} : number r v h = some out ↔
    Strings.Coerced (ops r) h v .number (ops r).codec.asNumber out := Strings.coerce_iff

theorem nonprimitive (r : Request) (yes : r.options = .field .nonPrimitive) (log : List Event) :
    number r (.object 1) {(setup r) with extra := log} = some (.typeError,
      mark (mark {(setup r) with extra := log} .valueOf) .toString) := by
  obtain ⟨shared,t,len,opts⟩ := r
  change opts = _ at yes
  subst opts
  rfl

theorem inherited (r : Request) (yes : r.length = .toString n) :
    number r (.object 0) (setup r) = some (.normal (.ofNat n),
      mark (mark (setup r) .inherited) .toString) := by
  obtain ⟨shared,t,len,opts⟩ := r
  change len = _ at yes
  subst len
  rfl

end JsProof.Objects.Buffers.Build
