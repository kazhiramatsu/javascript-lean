import FlowClassScheduleFields
import FlowClassHeritageApply

/-! Construct the superclass, install an inherited setter, and select
    it as the optional parent before name capture. The subclass binding
    is not in scope during capture or static initialization. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.ClassSchedule.ScheduleFlow
open Objects
open GeneratorMeta (V key str num flag)
open ObjectBox (World State put)
open AssignmentProperty (Layout declare)
open CompoundAccess (plain)
open SuperMethod.MethodFlow (Code noCalls no_calls make)
open Flow.Linear (emit effect machine effect_of_implements sequence fetch insist lookup test)
open ObjectBox (Brand)
open Objects.ClassDefinition (Parent Heritage method)
open Objects.ClassDefinition (Field Pending Captured Filled Interrupted)
open Flow.Linear.Commands (receipt)
open Flow.Linear (isolate isolate_eq)
open ClassStatic.StaticFlow (blank blank_effect)

abbrev Script := Flow.Linear.Code Machine

def base : Script Unit :=
  .read fun m =>
  fetch (fresh m.heap "Super") fun _ =>
  (isolate m.heap (blank "Super")).bind fun r =>
  (isolate r.2 (make (ObjectBox.functionObject 1))).bind fun setter =>
  (isolate setter.2 (ClassBuild.BuildFlow.define r.1.prototype (key "f")
    (.accessor none (some setter.1) false true))).bind fun after =>
  .write {m with heap := put after.2 "Super" (.object r.1.ctor),super := some r.1} (.done ())

theorem base_effect (m) :
    effect base m = m.base.map receipt := by
  rw [base,effect,Machine.base]
  cases fresh m.heap "Super" with
  | none => rfl
  | some _ =>
    dsimp only [fetch,Option.bind_eq_bind,Option.bind_some]
    rw [sequence,isolate_eq,blank_effect]
    cases ClassStatic.blank m.heap "Super" with
    | none => rfl
    | some pair =>
      rcases pair with ⟨layout,h⟩
      dsimp only [Option.bind_eq_bind,Option.bind_some,Option.map_some]
      rw [sequence,isolate_eq]
      dsimp only [make,emit,effect,Option.bind_eq_bind,Option.bind_some,Option.map_some]
      rw [sequence,isolate_eq,ClassBuild.BuildFlow.define_effect]
      let setter := h.allocate (ObjectBox.functionObject 1)
      cases ClassBuild.define setter.2 layout.prototype (key "f")
          (.accessor none (some setter.1) false true) <;> rfl

def prepare (m : Machine) (d : Declaration) : Code (Option ObjectId × Layout) :=
  .read fun h =>
  fetch (fresh h d.name) fun _ =>
  if d.inherited then
    fetch m.super fun layout =>
    insist (decide (ObjectBox.lookup h "Super" = some (.object layout.ctor))) <|
    (ClassBuild.BuildFlow.extendsClass layout.ctor).bind fun parent =>
    (ClassBuild.BuildFlow.build d.name parent).bind fun cls =>
      .done (some layout.ctor,cls)
  else (blank d.name).bind fun cls => .done (none,cls)

theorem prepare_effect (m d) :
    effect (prepare m d) m.heap = (m.prepare d).map fun r => ((r.1,r.2.1),r.2.2) := by
  rw [prepare,effect,Machine.prepare]
  cases fresh m.heap d.name with
  | none => rfl
  | some _ =>
    dsimp only [fetch,Option.bind_eq_bind,Option.bind_some]
    cases d.inherited with
    | false =>
      rw [ite_eq_right (by decide : false ≠ true),ite_eq_right (by decide : false ≠ true),
        sequence,blank_effect]
      cases ClassStatic.blank m.heap d.name <;> rfl
    | true =>
      rw [ite_eq_left rfl,ite_eq_left rfl]
      cases m.super with
      | none => rfl
      | some layout =>
        dsimp only [Option.bind_some]
        cases decide (ObjectBox.lookup m.heap "Super" = some (.object layout.ctor))
        · rfl
        dsimp only [insist,guard,Option.pure_def]
        rw [ite_eq_left rfl,ite_eq_left rfl]
        dsimp only [Option.bind_eq_bind,Option.bind_some]
        rw [sequence,ClassBuild.BuildFlow.extends_effect]
        cases ClassBuild.extendsParent m.heap layout.ctor with
        | none => rfl
        | some pair =>
          rcases pair with ⟨parent,t⟩
          dsimp only [Option.bind_eq_bind,Option.bind_some]
          rw [sequence,ClassBuild.BuildFlow.build_effect]
          cases ClassBuild.build t d.name parent <;> rfl

end JsProof.Test262.ClassSchedule.ScheduleFlow
