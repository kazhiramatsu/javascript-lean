import FlowClassExtendsPrepare
import FlowSeries

/-! A proxy forwards the prototype lookup on its target but keeps
    the proxy as receiver. Constructor rejection precedes any such
    read. An unsupported trap body therefore need not run. -/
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

def poison (msg : Values.Text) : Dispatcher := fun _ _ _ =>
  (make {prototype := some (SuperErrors.testCtor + 1), properties := [(key "message",.fresh (.primitive (.text msg)))]}).bind fun id =>
    .done (.throwValue (.object id))

theorem poison_iff (msg) : Dispatches machine (poison msg) (ClassOverride.poison msg) := by
  intro getter receiver args h out t
  rw [Flow.Linear.runs_iff]
  rfl

def read (r : Rejection) (f : Fn) (id : ObjectId) : Code (Objects.Completion V) :=
  match r.poison with
  | .getter msg | .setter msg => ClassBuild.BuildFlow.read (poison msg) id
  | .trap _ => .blocked "proxy trap on constructible subject"
  | .absent =>
    match r.subject with
    | .proxy _ => .read fun h =>
      Flow.OrdinaryAccess.get noCalls f.base (key "prototype") (.object id) h.nodes.length
    | _ => ClassBuild.BuildFlow.read noCalls id

theorem read_iff (r f) : Reads machine (Rejection.ops r f) (read r f) := by
  intro id _ h out t
  change Flow.Runs machine (read r f id) h out t ↔ r.read f h id = some (out,t)
  rw [read.eq_def,Rejection.read.eq_def]
  cases r.poison with
  | getter msg | setter msg =>
    dsimp only [ClassBuild.BuildFlow.read,ordinaryGet]
    rw [Flow.Runs.read_iff]
    exact Flow.OrdinaryAccess.get_iff (poison_iff msg) ..
  | trap msg => exact Flow.Effect.Implements.blocked _
  | absent =>
    dsimp only
    cases r.subject <;>
      dsimp only [ClassBuild.BuildFlow.read,ordinaryGet] <;>
      rw [Flow.Runs.read_iff] <;>
      exact Flow.OrdinaryAccess.get_iff no_calls ..

def reject (ops : Heritage State) (get : Flow.ClassHeritage.Reader State Empty Empty)
    (v : V) (e : Expected) : Code Unit :=
  (choose ops get v).bind fun out => insist (e.accepts out) (.done ())

theorem reject_effect {ops : Heritage State} {get} (ok : Reads machine ops get) (v e h) :
    effect (reject ops get v e) h = (expect ops h v e).map fun t => ((),t) := by
  rw [reject,seq_effect,effect_of_implements (choose_iff ok _),expect]
  cases ClassDefinition.select ops h v with
  | none => rfl
  | some pair =>
    rcases pair with ⟨out,t⟩
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    cases e.accepts out <;> rfl

def attempt (r : Rejection) : Code Unit :=
  (subject r.subject).bind fun f =>
  (prepare f.self r.poison).bind fun _ =>
    reject (r.ops f) (read r f) (.object f.self) r.expected

theorem attempt_effect (r h) :
    effect (attempt r) h = (r.run h).map fun t => ((),t) := by
  rw [attempt,seq_effect,subject_effect,Rejection.run]
  cases Subject.make h r.subject with
  | none => rfl
  | some f =>
    dsimp only [Option.bind_eq_bind,Option.bind_some,Option.map_some]
    rw [seq_effect,prepare_effect]
    cases Poison.prepare f r.poison with
    | none => rfl
    | some w => exact reject_effect (read_iff r f) _ _ w

def trials := Flow.Series.compile attempt

theorem trials_effect (rs h) :
    effect (trials rs) h = (attempts h rs).map fun t => ((),t) := by
  unfold trials
  induction rs generalizing h with
  | nil => rfl
  | cons r rs ih =>
    rw [Flow.Series.compile,seq_effect,attempt_effect,attempts]
    cases r.run h with
    | none => rfl
    | some t => exact ih t

theorem trials_append {xs ys h t} :
    Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (trials (xs ++ ys)) h)
      (Flow.VM.start (.done ()) t) ↔
      ∃ u, Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (trials xs) h)
          (Flow.VM.start (.done ()) u) ∧
        Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (trials ys) u)
          (Flow.VM.start (.done ()) t) :=
  Flow.Series.trace_append

end JsProof.Test262.ClassExtends.ExtendsFlow
