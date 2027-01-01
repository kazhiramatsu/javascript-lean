import FlowDynamicSourceIssue
import FlowModuleDynamicTrace
import FlowLinearPrefix

/-! Combine conversion and source lookup with the same rejection VM as
    dynamic evaluation. The prefix returns the actual argument and cause.
    Both the requested expansion and the final receipt must agree with it. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.DynamicSourceComposition
open DynamicSource (Host Loaded Phase Response Operand Script Conversion Rejects calls requests)
open ModuleDynamic (Argument Cause)
open Flow.Linear (effect fetch machine)
open Flow (Runs)

open ModuleDynamic (State)
open ModuleDynamicComposition (Job processor launch initial)

def after (p : ModuleDynamic.Program) (early : Bool) (result : Argument × Cause) :=
  LinearJobs.driver (processor p result.2) (launch p result.2 early)
    (ModuleDynamic.observed p result.2 true)

def program (s : Script) (early : Bool) :=
  Flow.LinearPrefix.compile (issue s.operand s.program.argument) (after s.program early)

def Trace (s : Script) (c : Cause) (early : Bool)
    (first : State) (jobs : List Job) (t : State) : Prop :=
  Flow.VM.Trace (Flow.LinearPrefix.expansion (LinearJobs.expansion (processor s.program c)))
    (Flow.VM.start (program s early) ({},initial {}))
    (Flow.VM.start (.done ((s.program.argument,c),(first,jobs)))
      (expected s.operand s.program.argument,t))

def ValidFiles (caller : String) (files : List Modules.File) : Argument → Prop
  | .object _ => files = []
  | .string path => ∃ f, files = [f] ∧ DynamicSource.JavaScript caller path f

variable {s : Script} {c : Cause} {early : Bool} {first t : State} {jobs : List Job}
  {caller : String} {files : List Modules.File} {arg : Argument}

theorem files_iff :
    ValidFiles caller files arg ∧ cause arg = c ↔ Rejects caller arg files (requests arg) c := by
  constructor
  · cases arg with
    | object =>
      rw [ValidFiles]
      rintro ⟨rfl,rfl⟩
      exact .abrupt
    | string =>
      rw [ValidFiles]
      rintro ⟨⟨f,rfl,present⟩,rfl⟩
      exact .source present fun _ api st => resume_iff.mp (missing_source api {} st)
  · intro ok
    cases arg with
    | object => cases ok; exact ⟨rfl,rfl⟩
    | string =>
      cases ok with
      | source present _ => exact ⟨⟨_,rfl,present⟩,rfl⟩

theorem trace_iff : Trace s c early first jobs t ↔
    Issued s.operand s.program.argument c ∧
    ModuleDynamicComposition.Trace s.program c early true first jobs t :=
  Flow.LinearPrefix.trace_iff

theorem Trace.entered (h : Trace s c early first jobs t) :
    stage (expected s.operand s.program.argument) ≠ .dormant :=
  DynamicSourceComposition.entered (trace_iff.mp h).1

theorem Trace.effects (h : Trace s c early first jobs t) :
    t.engine.queue = [] ∧ t.assertions = [(c.reason,true)] ∧
    t.reports = [ModuleDynamic.returned] ∧ t.engine.unhandled = [] := by
  have done := ModuleDynamicComposition.success_iff.mp ⟨_,_,(trace_iff.mp h).2⟩
  exact ⟨done.no_more_jobs,done.observation.assertion,done.observation.reports,
    done.observation.handled⟩

end JsProof.Test262.DynamicSourceComposition
