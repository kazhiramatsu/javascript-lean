import Test262RegExpWidePattern
import Test262RegExpSweepBindings

/-! Explicit Number properties for RegExp construction and lastIndex
operands. Attributes follow ECMA-262 (2025) §§19.1.1, 21.1.2.6–7.
Every access checks the realm's actual lookup path. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
namespace JsProof.Test262.RegExpWide
open Objects
open TopLevel (Env)
open RegExpIterator (globalId functionPrototype)
open RegExpMatch (Lookup resolve Resolved resolved)
open PrimitiveHome (key)
open Values (Number)

def maxFinite := Number.ofBits 0x7fefffffffffffff
def numeric (x : Number) := Objects.Value.primitive (.number x)
def locked (x : Number) := Descriptor.data (numeric x) false false false

def origin := RegExpModifier.initial.heap
def numberId := origin.nodes.length

def numberObject := StringScripts.proto functionPrototype
  [(key "MAX_SAFE_INTEGER",locked maximum),(key "MAX_VALUE",locked maxFinite)]

def global :=
  let root := (origin.node globalId).getD {}
  (root.put (key "Number") (BoxedBrand.link numberId)).put (key "Infinity") (locked .posInfinity)

def initial : StringFlags.Realm :=
  ⟨((origin.setNode globalId global).allocate numberObject).2,RegExpModifier.initial.scope⟩

def start : Env := ⟨global,[]⟩

inductive Constant where
  | safe | finite | infinity
  deriving Lean.ToExpr

def Constant.value : Constant → Number
  | .safe => maximum
  | .finite => maxFinite
  | .infinity => .posInfinity

def access (field : String) (v : Number) : List Lookup :=
  [⟨globalId,key "Number",.object numberId⟩,⟨numberId,key field,numeric v⟩]

def Constant.path : Constant → List Lookup
  | .safe => access "MAX_SAFE_INTEGER" maximum
  | .finite => access "MAX_VALUE" maxFinite
  | .infinity => [⟨globalId,key "Infinity",numeric .posInfinity⟩]

theorem globals :
    initial.heap.node globalId = some start.target ∧ initial.heap.node numberId = some numberObject ∧
    numberObject.own (key "MAX_SAFE_INTEGER") = some (locked maximum) ∧
    numberObject.own (key "MAX_VALUE") = some (locked maxFinite) ∧
    global.own (key "Infinity") = some (locked .posInfinity) :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem primitives (c : Constant) : Resolved initial.heap c.path := by
  apply resolved
  cases c <;> rfl

end JsProof.Test262.RegExpWide
