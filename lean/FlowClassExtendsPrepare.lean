import FlowClassExtendsSubject

/-! Observable traps and hostile accessors are installed on the
    designated callable before class heritage is checked. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.ClassExtends.ExtendsFlow
open Objects
open GeneratorMeta (V key str num flag)
open ObjectBox (World State put)
open AssignmentProperty (Layout declare)
open CompoundAccess (plain)
open SuperMethod.MethodFlow (Code noCalls no_calls make)
open Flow.Linear (emit effect machine effect_of_implements fetch insist lookup test)
open ObjectBox (Brand)
open Objects.ClassDefinition (Parent Heritage method)
open Flow.ClassHeritage (choose Reads)
open ClassBuild.BuildFlow (generated generated_effect generated_shape)
open SuperMethod.MethodFlow (Dispatcher)
open Flow.OrdinaryAccess (Dispatches)
open Flow.ClassHeritage (choose_iff)
open Flow.Linear renaming sequence → seq_effect

def accessor (id fn : ObjectId) (setter configurable : Bool) : Code Unit :=
  let tag := if setter then "set" else "get"
  let flags := if configurable then [(key "configurable",flag true)] else []
  ClassBuild.BuildFlow.accessor id (key "prototype") ((key tag,.object fn)::flags)

theorem accessor_effect (id fn setter configurable h) :
    effect (accessor id fn setter configurable) h =
      (ClassExtends.accessor h id fn setter configurable).map fun t => ((),t) := by
  unfold accessor ClassExtends.accessor
  rw [ClassBuild.BuildFlow.accessor_effect]
  let tag := if setter then "set" else "get"
  let flags := if configurable then [(key "configurable",flag true)] else []
  let desc := ObjectBox.literalObject h ((key tag,.object fn)::flags)
  dsimp only
  cases Objects.Properties.defineProperty .object ClassOverride.descriptorHooks desc.2 desc.2.nodes.length
      (.object id) (key "prototype") desc.1 with
  | none => rfl
  | some pair =>
    rcases pair with ⟨status,w⟩
    cases status with
    | normal v =>
      cases v with
      | object result =>
        dsimp only [Option.bind_eq_bind,Option.bind_some]
        cases decide (id = result) <;> rfl
      | _ => rfl
    | _ => rfl

def install (id : ObjectId) (setter : Bool) : Code Unit :=
  (generated .undef).bind fun fn => accessor id fn setter false

theorem install_effect (f setter) :
    effect (install f.self setter) f.heap = (poisonAccessor f setter).map fun t => ((),t) := by
  rw [install,seq_effect,generated_effect,poisonAccessor,generated_shape]
  exact accessor_effect ..

def prepare (id : ObjectId) : Poison → Code Unit
  | .absent => .done ()
  | .getter _ => install id false
  | .setter _ => install id true
  | .trap _ => (generated .undef).bind fun fn =>
    (ObjectBox.BoxFlow.record [(key "get",.object fn)]).bind fun _ => .done ()

theorem prepare_effect (f p) :
    effect (prepare f.self p) f.heap = (Poison.prepare f p).map fun t => ((),t) := by
  cases p with
  | absent => rfl
  | getter _ => exact install_effect f false
  | setter _ => exact install_effect f true
  | trap _ =>
    rw [prepare,seq_effect,generated_effect,Poison.prepare,generated_shape]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [seq_effect,ObjectBox.BoxFlow.record_effect]
    rfl

end JsProof.Test262.ClassExtends.ExtendsFlow
