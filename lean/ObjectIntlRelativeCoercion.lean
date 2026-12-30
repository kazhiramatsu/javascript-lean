import ObjectIntlRelativeSteps
import ObjectTag

/-!
The source literals have a passive prototype. The inherited valueOf
returns its receiver, which causes fallback to toString for number
conversion. Numeric methods run only on their own literal, with no
arguments. The ordinary object tag uses the regular @@toStringTag
lookup. Each temporary literal is local to one conversion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Relative
open Values (Number)
open Conversion (toStringKey valueOfKey)

inductive Literal where
  | empty | nanText | nanValue | sevenText | sevenValue
  deriving Repr, Lean.ToExpr, DecidableEq

def Literal.id : Literal → ObjectId
  | .empty => 5
  | .nanText => 6
  | .nanValue => 7
  | .sevenText => 8
  | .sevenValue => 9

def rangeProto : ObjectId := 10
def receiver : ObjectId := 11
def number (n : Number) : Value := .primitive (.number n)
def proto : Object := {properties:=[(toStringKey,.data (.object 1) true false true),
    (valueOfKey,.data (.object 2) true false true)]}
def bare : Object := {prototype:=some 0}
def textField (i : ObjectId) := bare.put toStringKey (.fresh (.object i))
def valueField (i : ObjectId) := bare.put valueOfKey (.fresh (.object i))

def heap : Heap Unit := ⟨[proto,{},{},{},{},bare,
   (textField 3).put valueOfKey (.fresh .undef),
   (valueField 3).put toStringKey (.fresh .undef),
   textField 4,valueField 4,{},{}],()⟩

def reject : Calls Unit := fun _ _ _ h => (.typeError,h)
def tag : Tagging.Operations Unit where
  realm := ⟨0,fun _ => none,fun _ _ _ => ()⟩
  brands := ⟨fun _ _ => false,fun _ _ => .ordinary⟩
  slots := fun _ _ => {}
  get h i k r := get reject h i k r 2

def invoke (h : Heap Unit) (fn self : Value) (args : List Value) :
    Option (Outcome Unit Value) := do
  guard (args = [])
  let .object id := self | none
  match fn with
  | .object 1 => Tagging.run tag h self
  | .object 2 => some (.normal self,h)
  | .object 3 =>
    guard (id = 6 ∨ id = 7)
    return (.normal (number .nan),h)
  | .object 4 =>
    guard (id = 8 ∨ id = 9)
    return (.normal (number (.ofNat 7)),h)
  | _ => none

def conversion : Conversion.Operations Unit where
  get h i k := get reject h i k (.object i) 2
  callable _ fn := match fn with
    | .object id => decide (1 ≤ id ∧ id ≤ 4)
    | _ => false
  call := invoke

def ops (sym : SymbolId) (codec : Strings.Codec) : Strings.Ops Unit where
  conversion := conversion
  toPrimitive := sym
  codec := codec
  isRegExp := fun _ _ => none

theorem empty_tag : Tagging.Describes tag heap (.object Literal.empty.id)
    (.normal (.primitive (.text (Tagging.ascii "[object Object]"))),heap) :=
  Tagging.sound (by rfl)

theorem read_property {h i k out} :
    conversion.get h i k = some out ↔ Get reject h i k (.object i) 2 out :=
  get_iff.symm

theorem no_arguments {h fn self args out} (ok : invoke h fn self args = some out) :
    args = [] := by
  cases args with
  | nil => rfl
  | cons => cases ok

end JsProof.Objects.Intl.Relative
