import Test262BoxedRealm
import Test262NumberSurface
import ObjectBoxingLaws

/-! Extend the common boxed-brand projection with the prototype
backlinks, the Number formatting methods and Function.prototype.
Only properties touched by the wrapper scripts are exposed. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.WrapperInheritance
open Objects
open Values (Datum Number Text)
open BoxedBrand (Family State World Method link Reads)
open PrimitiveHome (key)

inductive Wrapper where
  | numeric | boolean
  deriving Repr, DecidableEq, Lean.ToExpr

def Wrapper.family : Wrapper → Family
  | .numeric => .number
  | .boolean => .boolean

def Wrapper.input : Wrapper → Option Nat → Datum
  | .numeric,n => .number (.ofNat (n.getD 0))
  | .boolean,n => .flag (decide (0 < n.getD 0))

def Wrapper.method : Wrapper → Method
  | .numeric => .numberValue
  | .boolean => .booleanValue

def Wrapper.proto (w : Wrapper) := w.family.proto
def Wrapper.ctor (w : Wrapper) := w.family.ctor

def functionProto := 21
def globalNode : Object :=
  {BoxedBrand.globalNode with properties :=
    (key "Function",link 26) :: BoxedBrand.globalNode.properties}

def constructor (w : Wrapper) : Object :=
  {prototype := some functionProto,properties := [
    (key "length",BoundProperties.length 1),
    (key "prototype",.data (.object w.proto) false false false)]}

def methods : Wrapper → List (Key × Descriptor)
  | .boolean => []
  | .numeric => [(key "toLocaleString",link 22),(key "toFixed",link 23),
    (key "toExponential",link 24),(key "toPrecision",link 25)]

def home (w : Wrapper) : Object :=
  let o := BoxedBrand.familyNode w.family
  {o with properties := (key "constructor",link w.ctor) :: o.properties ++ methods w}

def initial : World :=
  ⟨[BoxedBrand.parent none 6, globalNode, home .boolean, home .numeric,
    BoxedBrand.familyNode .string, BoxedBrand.parent (some 0) 14,
    {}, {}, {}, {}, {}, {}, {}, {}, {}, {}, BoxedBrand.constructorNode 0,
    constructor .boolean,constructor .numeric,BoxedBrand.constructorNode 4,
    BoxedBrand.constructorNode 5,{prototype := some 0}, {}, {}, {}, {},
    BoxedBrand.constructorNode functionProto],{slots := BoxedBrand.baseSlots}⟩

structure Pristine (w : Wrapper) : Prop where
  binding : Reads initial 1 w.family.name w.ctor
  locate : Reads initial w.ctor "prototype" w.proto
  ctorNode : initial.node w.ctor = some (constructor w)
  protoNode : initial.node w.proto = some (home w)
  back : Reads initial w.proto "constructor" w.ctor
  value : Reads initial w.proto "valueOf" w.method.id
  slot : BoxedBrand.ThisValue w.family initial.extra.slots (.object w.proto) w.family.zero

theorem pristine (w : Wrapper) : Pristine w := by
  cases w <;> constructor
    <;> first | rfl | exact BoxedBrand.prototype_slot _ | (intro call;exact get_iff.mpr rfl)

theorem roots :
    Reads initial 1 "Object" 16 ∧ Reads initial 16 "prototype" 0 ∧
    Reads initial 1 "Function" 26 ∧ Reads initial 26 "prototype" functionProto := by
  refine ⟨?_,?_,?_,?_⟩ <;> intro call <;> exact get_iff.mpr rfl

theorem parents (w : Wrapper) (r : Boxing.Realm State) :
    Lineage.isPrototypeOf r initial (.object functionProto) (.object w.ctor) =
      some (.normal true,initial) ∧
    Lineage.isPrototypeOf r initial (.object 0) (.object w.proto) =
      some (.normal true,initial) := by
  cases w <;> constructor <;> exact (Lineage.object_test r rfl).1

theorem ordinary (w : Wrapper) : (home w).prototype = some 0 := rfl

end JsProof.Test262.WrapperInheritance
