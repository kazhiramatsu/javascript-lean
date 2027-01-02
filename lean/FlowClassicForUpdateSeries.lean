import FlowClassicForUpdateHistory
import FlowClassicForDeepBindings
import FlowSeries
import Test262ClassicForUpdate

/-!
The early assignment reads a previously hoisted property. Each later
cycle runs against the preceding frame, including the numeric history,
the count of allocated arrows, and the untouched var binding.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ClassicForUpdateComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff done_iff)
open ClassicForComposition (Actions Models Execution execution_iff within within_iff)
open ClassicForUpdate (Event Head Test Body Update Cycle Op Relation)
open ForOf (Exit Scalar Fault)
open ClassicForUpdate (Exact fits Sound Goal Job normal budget)
variable {s t : Memory} {j : Job} {r : ClassicFor.Final Memory}
open ClassicForUpdate (Prelude finalChecks)
variable {p : ClassicForUpdate.Program} {strict : Bool}


def Ready (kind : Prelude) (strict : Bool) : Prop :=
  match kind with
  | .hoisted => Trace (ClassicForDeepComposition.assignSelf strict)
      (.own false .undef) () (.own false .undef)
  | _ => True

theorem ready_iff {kind : Prelude} : Ready kind strict ↔ ClassicForUpdate.Ready kind strict := by
  cases kind with
  | hoisted => exact ClassicForDeepComposition.self_iff
  | _ => exact Iff.rfl

def steps (jobs : List Job) := Flow.Series.compile job jobs

theorem series_iff {jobs : List Job} :
    Trace (steps jobs) s () t ↔ ClassicForUpdate.Series jobs s t := by
  induction jobs generalizing s with
  | nil =>
    rw [steps,Flow.Series.compile,done_iff,and_iff_right rfl]
    exact ⟨fun eq => by cases eq;exact .empty,fun tr => by cases tr;rfl⟩
  | cons j jobs ih =>
    change Trace ((job j).bind fun _ => steps jobs) s () t ↔ _
    rw [AnnexEvalComposition.then_iff]
    constructor
    · rintro ⟨u,first,rest⟩
      exact .next (job_iff.mp first) (ih.mp rest)
    · intro tr
      cases tr with
      | next first rest => exact ⟨_,job_iff.mpr first,ih.mpr rest⟩

theorem cut {xs ys : List Job} :
    Trace (steps (xs ++ ys)) s () t ↔ ∃ u, Trace (steps xs) s () u ∧ Trace (steps ys) u () t :=
  Flow.Series.trace_append

def run (p : ClassicForUpdate.Program) :=
  (steps (p.first::p.rest)).bind fun _ => observe [finalChecks p.start] (.done ())

theorem run_iff : Trace (run p) s () t ↔
    Trace (steps (p.first::p.rest)) s () t ∧ finalChecks p.start t = true := by
  rw [run,AnnexEvalComposition.then_iff]
  constructor
  · rintro ⟨u,first,last⟩
    rw [Trace,Flow.VM.execution_iff,observe_iff,Flow.Runs.done_iff,
      List.all_cons,List.all_nil,Bool.and_true] at last
    obtain ⟨ok,_,rfl⟩ := last
    exact ⟨first,ok⟩
  · rintro ⟨first,ok⟩
    refine ⟨t,first,?_⟩
    rw [Trace,Flow.VM.execution_iff,observe_iff,List.all_cons,List.all_nil,Bool.and_true]
    exact ⟨ok,.done⟩

def Observed (p : ClassicForUpdate.Program) := ∃ t, Trace (run p) {} () t

theorem observed_iff : Observed p ↔ ClassicForUpdate.Observed p := by
  constructor
  · rintro ⟨t,ok⟩
    obtain ⟨tr,last⟩ := run_iff.mp ok
    have series := series_iff.mp tr
    exact ⟨t,series,last,series.exact⟩
  · rintro ⟨t,series,last,_⟩
    exact ⟨t,run_iff.mpr ⟨series_iff.mpr series,last⟩⟩

end JsProof.Test262.ClassicForUpdateComposition
