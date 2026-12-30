import Test262StringCodes
import Test262MethodCatch
import Test262IntrinsicTypeRules
import Test262IntrinsicPresenceCall

/-! A projection of String, its static functions, and the inherited
Object.prototype.hasOwnProperty. Method IDs are independent of the
ordinary properties whose values contain those IDs. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 19000
set_option maxHeartbeats 2500000
namespace JsProof.Test262.StringCodeAlias
open Objects
open StringCodes (Method)
open PrimitiveHome (key)
open StringScripts (World getter)

def entry (m : Method) : Properties.Method := ⟨["String"],m.name,m.name,1⟩

def methodValue (m : Method) := Constructors.Callable.method (entry m)

def initial : World :=
  let proto : Objects.Object := {properties := [
    (Conversion.valueOfKey,BoxedBrand.link 2),(Conversion.toStringKey,BoxedBrand.link 3),
    (key "hasOwnProperty",BoxedBrand.link 40)]}
  let h := StringCodes.initial.setNode 0 proto
  {h with nodes := h.nodes ++ [GeneratorMeta.fn 38 "hasOwnProperty" 1]}

def picked (m : Method) :=
  StringCodes.Selected initial m initial ∧
  Get getter initial m.id (key "length") (.object m.id) 3
    (.normal (GeneratorMeta.num 1),initial) ∧
  Constructors.Binds (Properties.standard "String") ["String",m.name] (entry m) ∧
  ¬ Constructors.Constructible (methodValue m)

theorem linked (m : Method) : picked m := by
  refine ⟨StringCodes.selected ?_,get_iff.mpr ?_,?_,
    Constructors.method_not_constructor (entry m)⟩
  all_goals cases m <;> rfl

def visible (i : ObjectId) (k : Key) :=
  i == 35 && (decide (k = key "fromCharCode") || decide (k = key "fromCodePoint"))

def Own (m : Method) :=
  OwnCheck.Probe.Checked StringCalls.ops.conversion StringCalls.ops.toPrimitive visible
    .hasOwnProperty (.object 35) (GeneratorMeta.str m.name) initial
    (.normal (GeneratorMeta.flag true),initial)

theorem inherited : Get getter initial 35 (key "hasOwnProperty") (.object 35) 3
    (.normal (.object 40),initial) := get_iff.mpr rfl

theorem owns (m : Method) : Own m := by
  have keyed : OwnCheck.Probe.Keyed StringCalls.ops.conversion StringCalls.ops.toPrimitive
      initial (GeneratorMeta.str m.name) (.normal (key m.name),initial) :=
    OwnCheck.Probe.toKey_iff.mp rfl
  have shown : visible 35 (key m.name) = true := by cases m <;> rfl
  have read : initial.node 35 = some _ := rfl
  have result := OwnCheck.Probe.object_result (api:=.hasOwnProperty) shown keyed read
  cases m <;> exact result

def callable (i : ObjectId) := i == Method.units.id || i == Method.points.id

def Metadata (m : Method) (tag : Values.Text) (n : Nat) :=
  picked m ∧ IntrinsicType.typeOf callable (.object m.id) = .primitive (.text tag) ∧
    Get getter initial 35 (key "hasOwnProperty") (.object 35) 3 (.normal (.object 40),initial) ∧
      Own m ∧ n = 1

theorem metadata (m : Method) : Metadata m (Assignments.ascii "function") 1 :=
  ⟨linked m,by cases m <;> rfl,inherited,owns m,rfl⟩

end JsProof.Test262.StringCodeAlias
