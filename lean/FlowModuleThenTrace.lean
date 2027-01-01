import FlowModuleThenLog
import FlowModuleEffects

/-!
The live environment produced by the module graph is exactly the one
passed into the promise engine. Exclude thenable namespaces at launch
and on every subsequent resolution that requires this check.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.ModuleThenComposition
open ModuleThen (State World View Request Reaction Engine Action)
open ModuleDynamic (returned assertionFailed)
open Async (Outcome)
open Flow.Linear (effect fetch insist machine)
open Flow (Runs)

def begin (r : Request) : Code Unit :=
  .read fun s => insist (r.noThen s.view.world) (launch r)

def verdict (r : Request) (ok : Bool) : State → Bool :=
  if ok then ModuleThen.valid r else ModuleThen.failed r

def Trace (r : Request) (ok : Bool) (w : World) (first : State) (jobs : List Job) (t : State) : Prop :=
  LinearJobs.Trace (processor r) (begin r) (verdict r ok) (initial w) first jobs t

def Success (r : Request) (t : State) : Prop :=
  ∃ w first jobs,
    ModuleEffectsComposition.Evaluated (ModuleGlobal.model ModuleGlobal.standard) [r.target] r.name w ∧
    Trace r true w first jobs t

variable {r : Request} {ok : Bool} {w : World} {first t : State} {jobs : List Job}

theorem valid_iff : ModuleThen.valid r t = true ↔ ModuleThen.Delivered r t := by
  refine ⟨ModuleThen.delivered,fun h => ?_⟩
  simp only [ModuleThen.valid,Bool.and_eq_true_iff,decide_eq_true_eq]
  exact ⟨⟨⟨⟨⟨⟨h.quiet,h.trace⟩,h.reports⟩,h.results⟩,h.comparisons⟩,h.helpers⟩,h.counter⟩

theorem begins :
    effect (begin r) (initial w) = some ((),first) ↔
      r.noThen w = true ∧ ModuleThen.initial r w = some first := by
  rw [begin,effect,← launch_iff]
  change effect (insist (r.noThen w) (launch r)) (initial w) = _ ↔ _
  cases r.noThen w with
  | false =>
    constructor
    · intro bad; cases bad
    · intro bad; cases bad.1
  | true => exact ⟨fun h => ⟨rfl,h⟩,fun h => h.2⟩

theorem trace_iff : Trace r ok w first jobs t ↔
    r.noThen w = true ∧ ModuleThen.initial r w = some first ∧
      Reactions.Runs (engine r) first jobs t ∧ verdict r ok t = true := by
  rw [Trace,LinearJobs.trace_iff,begins,and_assoc]
  rfl

theorem success_iff : Success r t ↔ ModuleThen.Executes r t ∧ ModuleThen.Delivered r t := by
  constructor
  · rintro ⟨w,first,jobs,evaluation,trace⟩
    obtain ⟨absent,init,ran,post⟩ := trace_iff.mp trace
    have checked := drives ran
    exact ⟨⟨⟨w,first,(ModuleEffectsComposition.evaluated_iff _).mp evaluation,
      of_decide_eq_true absent,init,checked⟩,checked.stops⟩,valid_iff.mp post⟩
  · rintro ⟨⟨⟨w,first,evaluation,absent,init,d⟩,_⟩,post⟩
    obtain ⟨jobs,ran⟩ := history d
    exact ⟨w,first,jobs,(ModuleEffectsComposition.evaluated_iff _).mpr evaluation,
      trace_iff.mpr ⟨decide_eq_true absent,init,ran,valid_iff.mpr post⟩⟩

theorem Trace.order (h : Trace r true w first jobs t) : jobs.map operation = r.operations := by
  obtain ⟨_,init,ran,post⟩ := trace_iff.mp h
  exact ModuleThenComposition.order init ran (valid_iff.mp post)

theorem Trace.replay (h : Trace r true w first jobs t) (fuel : Nat) :
    ModuleThen.run r fuel first = some t ↔ r.operations.length < fuel := by
  have len := congrArg List.length h.order
  rw [List.length_map] at len
  rw [budget (trace_iff.mp h).2.2.1, len]

theorem Trace.failed (h : Trace r false w first jobs t) :
    t.reports = [assertionFailed] ∧ ¬ ModuleThen.Delivered r t :=
  let post := (trace_iff.mp h).2.2.2
  ⟨ModuleThen.failure post,ModuleThen.disjoint post⟩

end JsProof.Test262.ModuleThenComposition
