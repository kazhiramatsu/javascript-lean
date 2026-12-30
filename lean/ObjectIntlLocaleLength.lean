import ObjectIntlGetterFrame
import ObjectStringConversion
import ObjectArraySearchWindow

/-!
ECMA-402 §9.2.1 and ECMA-262 §§7.3.18, 7.1.1, 7.1.4, 7.1.22.
An ordinary array-like object (5) with a throwing length getter or a
coercion object (4). Its inherited Object.prototype.valueOf (1) returns
the object itself before the attempt to obtain toString. All successful
Get/Call instrumentation updates only the trace, preserving object slots.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Locales.Length
open Options (field constructor errorParent)
open Conversion (toStringKey valueOfKey)
open Values (Number)

inductive Name where
  | hook | value | text
  deriving Repr, DecidableEq, Lean.ToExpr

def primitive : SymbolId := 11
def Name.key : Name → Key
  | .hook => .symbol primitive
  | .value => valueOfKey
  | .text => toStringKey

inductive Kind where
  | length
  | lookup (name : Name)
  | method (name : Name)
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Event where
  | read (id : ObjectId) (key : Key)
  | invoke (fn receiver : ObjectId) (args : List Value)
  deriving Repr, DecidableEq

def hint := Conversion.Exotic.argument (some .number)
def Name.args : Name → List Value
  | .hook => [hint]
  | _ => []

def first := Event.read 5 (field "length")
def Name.path : Name → List Event
  | .hook => [first,.read 4 (.symbol primitive)]
  | .value => [first,.read 4 (.symbol primitive),.read 4 valueOfKey]
  | .text => [first,.read 4 (.symbol primitive),.read 4 valueOfKey,.invoke 1 4 [],
      .read 4 toStringKey]

def Kind.trace : Kind → List Event
  | .length => [first,.invoke 7 5 []]
  | .lookup n => n.path ++ [.invoke 7 4 []]
  | .method n => n.path ++ [.invoke 6 4 n.args]

abbrev Store := Heap (List Event)
def log (h : Store) (event : Event) : Store := {h with extra := h.extra ++ [event]}

def origin : Object := {properties := [(valueOfKey,.data (.object 1) true false true)]}
def getter := Descriptor.accessor (some 7) none true true
def obj : Object := {prototype:=some 0}
def nested : Kind → Object
  | .length => obj
  | .lookup n => obj.put n.key getter
  | .method n => obj.put n.key (.fresh (.object 6))

def layout (inner : Object) (length : Descriptor) : Store :=
  ⟨[origin,{},constructor 3 true,errorParent 2,inner,
      obj.put (field "length") length,{},{}],[]⟩

def start (k : Kind) := layout (nested k) (match k with
  | .length => getter
  | _ => .fresh (.object 4))

def error : Object := {prototype:=some 3}
def raises (h : Store) : Outcome (List Event) Value :=
  (.throwValue (.object h.nodes.length),(h.allocate error).2)

def calls : Calls (List Event) := fun fn self args h =>
  match self with
  | .object id =>
    if fn = 7 ∧ (id = 4 ∨ id = 5) ∧ args = [] then raises (log h (.invoke fn id args))
    else (.typeError,h)
  | _ => (.typeError,h)

def read (h : Store) (id : ObjectId) (key : Key) :=
  get calls (log h (.read id key)) id key (.object id) 2

def operations : Conversion.Operations (List Event) where
  get := read
  callable _ v := decide (v = .object 1 ∨ v = .object 6)
  call h method self args :=
    if self = .object 4 then
      if method = .object 1 ∧ args = [] then
        some (.normal self,log h (.invoke 1 4 []))
      else if method = .object 6 ∧ (args = [] ∨ args = [hint]) then
        some (raises (log h (.invoke 6 4 args)))
      else none
    else none

def ops : Strings.Ops (List Event) where
  conversion := operations
  toPrimitive := primitive
  codec := ⟨fun _ => none,fun _ => none,fun _ => none⟩
  isRegExp := fun _ _ => none

def obtainLength (h : Store) : Option (Outcome (List Event) Nat) := do
  let got ← read h 5 (field "length")
  got.bind fun val after =>
    (Strings.toNumber ops after val).map
      (Outcome.map fun n => ArraySearch.toLength (ArraySearch.truncate n))

def finish (k : Kind) := ({start k with extra:=k.trace}.allocate error).2

def hit (k : Kind) : Outcome (List Event) Nat :=
  (.throwValue (.object 8),finish k)

def symbolic := layout obj (.fresh (.symbol primitive))

end JsProof.Objects.Intl.Locales.Length
