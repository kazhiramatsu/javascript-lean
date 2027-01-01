import FlowClassExtendsCount

/-! A derived class can use a bound constructor after a prototype
    property has been supplied. Forwarding preserves the derived target
    through the wrapper. Compare the resulting internal prototype with
    the derived constructor's own prototype value. -/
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
open ClassBuild.BuildFlow (forward forward_effect)
open ClassDefault.DefaultFlow (constructBase base_effect field field_effect)

def create (target id : ObjectId) (layout : Layout) : Code ObjectId :=
  forward layout.ctor id
    (fun args nt => constructBase .empty args (ClassDefault.bindTarget id target nt))
    [] layout.ctor

theorem create_effect (target id layout h) :
    effect (create target id layout) h = ClassExtends.create target id layout h :=
  forward_effect (call := wrapped target id) (fun args nt s =>
    base_effect .empty args (ClassDefault.bindTarget id target nt) s) ..

def observe (layout : Layout) (self : ObjectId) : Code Unit :=
  .read fun h =>
  fetch (ClassDefault.prototypeOf h (.object self)) fun actual =>
  (ObjectBox.BoxFlow.load layout.ctor (key "prototype")).bind fun expected =>
    insist (decide (expected = actual)) (.done ())

theorem observe_effect (layout self h) :
    effect (observe layout self) h = (do
      let actual ← ClassDefault.prototypeOf h (.object self)
      guard (decide (ObjectBox.read h layout.ctor (key "prototype") = some actual))
      return h).map fun t => ((),t) := by
  rw [observe,effect]
  cases ClassDefault.prototypeOf h (.object self) with
  | none => rfl
  | some actual =>
    dsimp only [fetch,Option.bind_eq_bind,Option.bind_some]
    rw [seq_effect,ObjectBox.BoxFlow.load_effect]
    cases ObjectBox.read h layout.ctor (key "prototype") with
    | none => rfl
    | some expected =>
      dsimp only [Option.map_some,Option.bind_eq_bind,Option.bind_some]
      by_cases yes : expected = actual
      · subst expected
        rw [decide_eq_true rfl,decide_eq_true rfl]
        rfl
      · rw [decide_eq_false yes,decide_eq_false (fun eq => yes (Option.some.inj eq))]
        rfl

def derive (target id : ObjectId) : Code Unit :=
  (choose (boundOps id) (ClassBuild.BuildFlow.read noCalls) (.object id)).bind fun
    | .normal parent =>
      (ClassBuild.BuildFlow.build "C" parent).bind fun layout =>
      insist (decide (layout.ctor ≠ id)) <|
      (create target id layout).bind (observe layout)
    | _ => .blocked "expected bound superclass"

theorem derive_effect (target id u) :
    effect (derive target id) u = (do
      let (.normal parent,v) ← ClassDefinition.select (boundOps id) u (.object id) | none
      let (layout,w) ← ClassBuild.build v "C" parent
      guard (decide (layout.ctor ≠ id))
      let (self,z) ← ClassExtends.create target id layout w
      let actual ← ClassDefault.prototypeOf z (.object self)
      guard (decide (ObjectBox.read z layout.ctor (key "prototype") = some actual))
      return z).map fun t => ((),t) := by
  have ok : Reads machine (boundOps id) (ClassBuild.BuildFlow.read noCalls) :=
    ClassBuild.BuildFlow.reads no_calls (fun _ _ => rfl)
  rw [derive,seq_effect,effect_of_implements (choose_iff ok _)]
  cases ClassDefinition.select (boundOps id) u (.object id) with
  | none => rfl
  | some pair =>
    rcases pair with ⟨status,v⟩
    cases status with
    | normal parent =>
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      rw [seq_effect,ClassBuild.BuildFlow.build_effect]
      cases ClassBuild.build v "C" parent with
      | none => rfl
      | some made =>
        rcases made with ⟨layout,w⟩
        dsimp only [Option.bind_eq_bind,Option.bind_some]
        cases decide (layout.ctor ≠ id)
        · rfl
        dsimp only [insist,guard,Option.pure_def]
        rw [ite_eq_left rfl,ite_eq_left rfl]
        dsimp only [Option.bind_eq_bind,Option.bind_some]
        rw [seq_effect,create_effect]
        cases ClassExtends.create target id layout w with
        | none => rfl
        | some r => exact observe_effect layout r.1 r.2
    | _ => rfl

def fromBound : Code Unit :=
  ordinary.bind fun pair =>
  (emit newProto).bind fun proto =>
  (field pair.2 "prototype" (.object proto)).bind fun _ => derive pair.1 pair.2

theorem bound_effect :
    effect fromBound SuperErrors.initial = boundClass.map fun t => ((),t) := by
  rw [fromBound,seq_effect,ordinary_effect,boundClass]
  cases boundPlain SuperErrors.initial with
  | none => rfl
  | some triple =>
    rcases triple with ⟨target,id,h⟩
    dsimp only [Option.bind_eq_bind,Option.bind_some,Option.map_some]
    rw [seq_effect,Flow.Linear.emit_effect]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [seq_effect,field_effect]
    cases ClassDefault.putField (newProto h).2 id "prototype" (.object (newProto h).1) with
    | none => rfl
    | some u => exact derive_effect target id u

end JsProof.Test262.ClassExtends.ExtendsFlow
