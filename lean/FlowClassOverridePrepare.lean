import FlowClassHeritageAccessor
import FlowClassHeritageApply
import Test262ClassOverride

/-! A static accessor is defined via a descriptor object. An instance
    accessor is installed on a separate prototype before the prototype
    is assigned to the base function. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.ClassOverride.OverrideFlow
open Objects
open GeneratorMeta (V key str num flag)
open ObjectBox (World State put)
open AssignmentProperty (Layout declare)
open CompoundAccess (plain)
open SuperMethod.MethodFlow (Code noCalls no_calls make)
open Flow.Linear (emit effect machine effect_of_implements sequence fetch insist lookup test)
open ObjectBox (Brand)
open Objects.ClassDefinition (Parent Heritage method)
open Flow.ClassHeritage (choose Reads)
open ClassBuild.BuildFlow (generated generated_effect generated_shape extendsClass extends_effect)
open ClassDefault.DefaultFlow (field field_effect)

def root (id setter : ObjectId) : Code Root :=
  .read fun h => .done ⟨id,setter,h⟩

def staticSetup (id : ObjectId) : Code Root :=
  (generated .undef).bind fun setter =>
  (ClassBuild.BuildFlow.accessor id (key "staticM") [(key "set",.object setter)]).bind fun _ =>
  root id setter

theorem static_effect (id h) :
    effect (staticSetup id) h = (staticSetter id h).map fun r => (r,r.heap) := by
  rw [staticSetup,sequence,generated_effect,staticSetter,generated_shape]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [sequence,ClassBuild.BuildFlow.accessor_effect]
  dsimp only
  let pair := ObjectBox.literalObject (ObjectBox.generated h .undef).2
    [(key "set",.object h.nodes.length)]
  cases Objects.Properties.defineProperty .object descriptorHooks pair.2 pair.2.nodes.length
      (.object id) (key "staticM") pair.1 with
  | none => rfl
  | some outcome =>
    rcases outcome with ⟨status,w⟩
    cases status with
    | normal v =>
      cases v with
      | object result =>
        dsimp only [Option.bind_eq_bind,Option.bind_some]
        cases decide (id = result) <;> rfl
      | _ => rfl
    | _ => rfl

def instanceSetup (id : ObjectId) (name : String) : Code Root :=
  (make {prototype := some Brand.ordinary.prototype}).bind fun proto =>
  (make (ObjectBox.functionObject 1)).bind fun fn =>
  (ClassBuild.BuildFlow.define proto (key name) (.accessor none (some fn) true true)).bind fun _ =>
  (field id "prototype" (.object proto)).bind fun _ => root id fn

theorem instance_effect (id name h) :
    effect (instanceSetup id name) h = (instanceSetter id name h).map fun r => (r,r.heap) := by
  rw [instanceSetup,sequence,instanceSetter]
  dsimp only [make,emit,effect,Option.bind_eq_bind,Option.bind_some]
  rw [sequence]
  dsimp only [effect,Option.bind_eq_bind,Option.bind_some]
  rw [sequence,ClassBuild.BuildFlow.define_effect]
  let base := h.allocate {prototype := some Brand.ordinary.prototype}
  let setter := base.2.allocate (ObjectBox.functionObject 1)
  cases ClassBuild.define setter.2 base.1 (key name) (.accessor none (some setter.1) true true) with
  | none => rfl
  | some w =>
    dsimp only [Option.bind_eq_bind,Option.bind_some,Option.map_some]
    rw [sequence,field_effect]
    cases ClassDefault.putField w id "prototype" (.object base.1) <;> rfl

def prepare (target : Target) : Code Root :=
  if target = .valueOf then root Brand.ordinary.ctor Brand.ordinary.method else
    (generated .undef).bind fun id =>
    if target.isStatic then staticSetup id else instanceSetup id target.name

theorem prepare_effect (target) :
    effect (prepare target) SuperErrors.initial =
      (ClassOverride.prepare target).map fun r => (r,r.heap) := by
  rw [prepare,ClassOverride.prepare]
  by_cases yes : target = .valueOf
  · rw [ite_eq_left yes,ite_eq_left yes]; rfl
  · rw [ite_eq_right yes,ite_eq_right yes,sequence,generated_effect,generated_shape]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    cases target.isStatic
    · exact instance_effect ..
    · exact static_effect ..

end JsProof.Test262.ClassOverride.OverrideFlow
