import FlowModuleSpaceCaller
import FlowModuleImportJobs

/-!
Resume the caller between publishing the namespace and settling the
result capability. Its private store threads through the callback while
Promise state remains unchanged. The number of checks must be positive.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.ModuleSpaceComposition
open ModuleImportSpace (Engine Reaction Report Request Goal Evidence observer)
open ModuleNamespace (Action Term Assertion World)
open ModuleLocals (query after_query query_eq record)
open Flow.Linear (Code effect machine expansion fetch insist isolate)
open Flow (Runs)

open ModuleImportComposition (reach notify)

def callback (r : Request) (graph : World) : Code World Bool :=
  (bindSpace r graph).bind fun _ =>
    (body r r.program.body).bind fun ok =>
      .read fun t => insist (decide (0 < t.checks)) (.done ok)

def deliver (r : Request) (before graph : World) :
    Code Engine ((Bool × World) × Async.Outcome) :=
  (reach (observer r.program.frame) true).bind fun _ =>
    (isolate before (callback r graph)).bind fun out =>
      (notify out.1 true).bind fun notice => .done (out,notice)

def Delivered (r : Request) (before graph : World) (out : Evidence) : Prop :=
  Flow.VM.Trace expansion (Flow.VM.start (deliver r before graph) {})
    (Flow.VM.start (.done ((out.passed,out.after),out.report.notice)) out.report.state)

variable {r : Request} {before graph t : World} {b : Bool} {out : Evidence}

theorem callback_iff : Runs machine (callback r graph) before b t ↔
    (∃ s, r.enter before graph = some s ∧
      ModuleImportSpace.execute r s r.program.body = some (t,b)) ∧ 0 < t.checks := by
  rw [callback,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨⟨⟩,s,first,more⟩
    obtain ⟨passed,u,checked,exit⟩ := Flow.Runs.bind_iff.mp more
    rw [Flow.Runs.read_iff] at exit
    cases count : decide (0 < u.checks) with
    | false => rw [count] at exit; cases exit
    | true =>
      rw [count] at exit
      cases exit
      exact ⟨⟨s,bindSpace_iff.mp first,body_iff.mp checked⟩,of_decide_eq_true count⟩
  · rintro ⟨⟨s,first,checked⟩,count⟩
    refine ⟨(),s,bindSpace_iff.mpr first,Flow.Runs.bind_iff.mpr ⟨b,t,body_iff.mpr checked,?_⟩⟩
    rw [Flow.Runs.read_iff,decide_eq_true count]
    exact .done

theorem delivery : Delivered r before graph out ↔
    Runs machine (callback r graph) before out.passed out.after ∧
    ModuleImportSpace.settled r.program.frame out.passed = some out.report := by
  rw [Delivered,Flow.VM.execution_iff,deliver,Flow.Runs.bind_iff,
    ← ModuleImportComposition.forwarded_iff,ModuleImportComposition.Reported,
    Flow.VM.execution_iff,ModuleImportComposition.observe,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨⟨⟩,mid,ready,more⟩
    obtain ⟨⟨b,t⟩,u,privateRun,exit⟩ := Flow.Runs.bind_iff.mp more
    obtain ⟨ran,rfl⟩ := Flow.Linear.isolate_iff.mp privateRun
    obtain ⟨notice,z,closed,done⟩ := Flow.Runs.bind_iff.mp exit
    cases done
    exact ⟨ran,(),mid,ready,closed⟩
  · rintro ⟨ran,⟨⟩,mid,ready,closed⟩
    refine ⟨(),mid,ready,Flow.Runs.bind_iff.mpr ⟨(out.passed,out.after),mid,
      Flow.Linear.isolate_iff.mpr ⟨ran,rfl⟩,?_⟩⟩
    exact Flow.Runs.bind_iff.mpr ⟨out.report.notice,out.report.state,closed,.done⟩

theorem Delivered.report (h : Delivered r before graph out) :
    ModuleImportSpace.Protocol out.passed out.report :=
  ModuleImportSpace.notified (delivery.mp h).2

end JsProof.Test262.ModuleSpaceComposition
