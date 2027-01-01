import FlowClassScheduleRealm

/-! Store a computed name once on the class. Every construction
    allocates a fresh receiver, then runs its pending instance fields
    without reevaluating names or replaying static initializers. -/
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

def declareClass (d : Declaration) : Script Unit :=
  .read fun m =>
  (isolate m.heap (prepare m d)).bind fun r =>
  (isolate r.2 (save d.items)).bind fun ps =>
  (isolate ps.2 (fill true r.1.2.ctor ps.1)).bind fun z =>
  .write (m.remember d r.1.1 r.1.2 ps.1 z.2) (.done ())

theorem declare_effect (d m) :
    effect (declareClass d) m = (m.define d).map receipt := by
  rw [declareClass,effect,sequence,isolate_eq,prepare_effect,Machine.define]
  cases m.prepare d with
  | none => rfl
  | some r =>
    rcases r with ⟨parent,cls,h⟩
    dsimp only [Option.map_some,Option.bind_eq_bind,Option.bind_some]
    rw [sequence,isolate_eq,save_effect]
    cases captureFields h d.items with
    | none => rfl
    | some captured =>
      rcases captured with ⟨ps,w⟩
      dsimp only [Option.map_some,Option.bind_eq_bind,Option.bind_some]
      rw [sequence,isolate_eq,fill_effect]
      cases applyFields true cls.ctor w ps <;> rfl

def allocate (cls : SavedClass) : Code ObjectId :=
  match cls.parent with
  | none => ClassDefault.DefaultFlow.constructBase .empty [] cls.layout.ctor
  | some parent =>
    ClassBuild.BuildFlow.forward cls.layout.ctor parent
      (ClassDefault.DefaultFlow.constructBase .empty) [] cls.layout.ctor

theorem allocate_effect (cls h) :
    effect (allocate cls) h = cls.allocate h := by
  rw [allocate,SavedClass.allocate]
  cases cls.parent with
  | none => exact ClassDefault.DefaultFlow.base_effect ..
  | some parent =>
    exact ClassBuild.BuildFlow.forward_effect (call := ClassDefault.base .empty)
      (ClassDefault.DefaultFlow.base_effect .empty) ..

def construct (dest name : String) : Script Unit :=
  .read fun m =>
  fetch (fresh m.heap dest) fun _ =>
  fetch (m.find name) fun cls =>
  (isolate m.heap (allocate cls)).bind fun pair =>
  (isolate pair.2 (fill false pair.1 cls.pending)).bind fun done =>
  .write {m with heap := put done.2 dest (.object pair.1)} (.done ())

theorem construct_effect (dest name m) :
    effect (construct dest name) m = (m.construct dest name).map receipt := by
  rw [construct,effect,Machine.construct]
  cases fresh m.heap dest with
  | none => rfl
  | some _ =>
    dsimp only [fetch,Option.bind_eq_bind,Option.bind_some]
    cases m.find name with
    | none => rfl
    | some cls =>
      dsimp only [Option.bind_some]
      rw [sequence,isolate_eq,allocate_effect]
      cases cls.allocate m.heap with
      | none => rfl
      | some r =>
        rcases r with ⟨id,h⟩
        dsimp only [Option.map_some,Option.bind_eq_bind,Option.bind_some]
        rw [sequence,isolate_eq,fill_effect]
        cases applyFields false id h cls.pending <;> rfl

theorem declared_iff {d m t} :
    Flow.Runs machine (declareClass d) m () t ↔ Declared m d t :=
  (Flow.Linear.Commands.exact_run (declare_effect d m)).trans ClassSchedule.declared_iff

theorem constructed_iff {dest name m t} :
    Flow.Runs machine (construct dest name) m () t ↔ Constructed m dest name t :=
  (Flow.Linear.Commands.exact_run (construct_effect dest name m)).trans ClassSchedule.constructed_iff

end JsProof.Test262.ClassSchedule.ScheduleFlow
