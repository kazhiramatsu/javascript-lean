import FlowClassScheduleProbe

/-! Compose statements on a single class table and object heap.
    Between two constructions, absence of a class declaration ensures
    that the initializer schedule is reused rather than recaptured. -/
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

def action : Action → Script Unit
  | .store declare x v => .read fun m =>
    insist (decide ((ObjectBox.lookup m.heap x).isNone = declare)) <|
    .write {m with heap := put m.heap x v} (.done ())
  | .parent => base
  | .define d => declareClass d
  | .make dest name => construct dest name
  | .verify p => .read fun m =>
    (isolate m.heap (probe p)).bind fun result =>
      .write {m with heap := result.2} (.done ())
  | .same x v => .read fun m => insist (decide (ObjectBox.lookup m.heap x = some v)) (.done ())
  | .own borrowed owner name expected => .read fun m =>
    (isolate m.heap (own borrowed owner name)).bind fun result =>
    insist (decide (result.1 = expected)) (.done ())

theorem action_effect (a m) :
    effect (action a) m = (m.step a).map receipt := by
  cases a with
  | store declare x v =>
    rw [action,effect,Machine.step]
    cases decide ((ObjectBox.lookup m.heap x).isNone = declare) <;> rfl
  | parent => exact base_effect _
  | define d => exact declare_effect d _
  | make dest name => exact construct_effect dest name _
  | verify p =>
    rw [action,effect,sequence,isolate_eq,probe_effect,Machine.step]
    cases p.run m.heap <;> rfl
  | same x v =>
    rw [action,effect,Machine.step]
    cases decide (ObjectBox.lookup m.heap x = some v) <;> rfl
  | own borrowed owner name expected =>
    rw [action,effect,sequence,isolate_eq,own_effect,Machine.step]
    cases ClassSchedule.own m.heap borrowed owner name with
    | none => cases expected <;> rfl
    | some actual => cases actual <;> cases expected <;> rfl

theorem action_iff {m a t} :
    Flow.Runs machine (action a) m () t ↔ Step m a t :=
  (Flow.Linear.Commands.exact_run (action_effect a m)).trans step_iff_action

def series := Flow.Series.compile action

theorem series_effect (xs m) :
    effect (series xs) m = (execute m xs).map receipt :=
  Flow.Linear.Commands.series (run := Machine.step) (walk := execute)
    action_effect (fun _ => rfl) (fun _ _ _ => rfl) m xs

theorem series_iff {xs m t} :
    Flow.Runs machine (series xs) m () t ↔ Executes m xs t :=
  (Flow.Linear.Commands.exact_run (series_effect xs m)).trans execute_iff

theorem series_append {xs ys m t} :
    Flow.Runs machine (series (xs ++ ys)) m () t ↔
      ∃ u, Flow.Runs machine (series xs) m () u ∧ Flow.Runs machine (series ys) u () t :=
  Flow.Series.append

theorem reused {m n r z xs dest name other}
    (first : Flow.Runs machine (construct dest name) m () n)
    (between : Flow.Runs machine (series xs) n () r)
    (no : xs.any Action.declares = false)
    (second : Flow.Runs machine (construct other name) r () z) :
    ∃ b i h t j u w, record m name = some b ∧
      Flow.Runs machine (allocate b) m.heap i h ∧
      Flow.Runs machine (fill false i b.pending) h () t ∧
      Flow.Runs machine (allocate b) r.heap j u ∧
      Flow.Runs machine (fill false j b.pending) u () w ∧
      put t dest (.object i) = n.heap ∧ put w other (.object j) = z.heap := by
  obtain ⟨b,i,h,t,j,u,w,stored,one,start,two,finish,done⟩ :=
    repeated (constructed_iff.mp first) (series_iff.mp between) no (constructed_iff.mp second)
  refine ⟨b,i,h,t,j,u,w,stored,?_,applied.mpr start,?_,applied.mpr finish,done⟩
  · rw [Flow.Linear.runs_iff,allocate_effect,allocation_iff]
    exact one
  · rw [Flow.Linear.runs_iff,allocate_effect,allocation_iff]
    exact two

end JsProof.Test262.ClassSchedule.ScheduleFlow
