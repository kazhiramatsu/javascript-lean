import FlowClassExecFailureObserve

/-! Retain both the heap at failure and the heap after the assertion.
    Trace includes the extra completion check required by Verified. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpExecError.ErrorFlow
open Objects
open Values (Text)
open Flow (Runs)
open Flow.Linear (machine effect sequence effect_of_implements)
open RegExpContext.ContextFlow (Plan heapCell)
open RegExpActions (Input Created Handler Installed Resumed operations)
open RegExpActions.ActionFlow (Port Implements Active begin begin_iff enter enter_iff table models)
open RegExpIterator (initial)
open RegExpWord (generatorId)
open StringScripts (State World proto)
open StringScripts.StringFlow (V Code OutcomeCode allocate operand operand_effect fire fires)
open StringIterationError (Observed)
open RegExpMatchError.ErrorFlow (expect expect_iff)
variable {p : Program} {h t u : World} {x : Input} {y : Handler Body}

def code (p : Program) : Plan Answer :=
  (begin p.input p.change).bind fun a =>
  heapCell.embed ((enter a body evaluate .active).bind (afterError a p.harness))

def Trace (p : Program) (u : World) : Prop :=
  ∃ r, Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (code p) initial)
    (Flow.VM.start (.done (.normal none)) r) ∧ r.heap = u

theorem trace_iff :
    Trace p u ↔ Created p.input ∧ ∃ y answer t,
      Installed p.input.create p.change y ∧
      Resumed p.input y evaluate .active (answer,t) ∧ Observed p.harness t (erase answer) u ∧
      RegExpExec.Requested (operations y evaluate) p.input.request u
        (RegExpExec.continuation p.input.request answer) (.normal none,u) := by
  constructor
  · rintro ⟨r,trace,rfl⟩
    obtain ⟨a,_,built,run⟩ := Runs.bind_iff.mp (Flow.VM.execution_iff.mp trace)
    obtain ⟨created,y,installed,rfl,rfl⟩ := begin_iff.mp built
    obtain ⟨_,action,rfl⟩ := heapCell.frame.mp run
    obtain ⟨answer,t,called,read⟩ := Runs.bind_iff.mp action
    exact ⟨created,y,answer,t,installed,(enter_iff implements).mp called,observed_run.mp read⟩
  rintro ⟨created,y,answer,t,installed,called,read⟩
  exact ⟨{y.realm with heap := u},Flow.VM.execution_iff.mpr
    (.bind (begin_iff.mpr ⟨created,y,installed,rfl,rfl⟩)
      (heapCell.frame.mpr ⟨u,.bind ((enter_iff implements).mpr called)
        (observed_run.mpr read),rfl⟩)),rfl⟩

theorem exact_trace :
    Trace p u ↔ Strings.allowed p.input.subject = true ∧ execute p = some u := by
  rw [trace_iff,RegExpIterator.CloneFlow.created_iff,execute]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨y,answer,t,installed,called,seen,_⟩
    rw [RegExpActions.ActionFlow.installed_iff.mpr installed]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [RegExpActions.ActionFlow.resumed_iff.mpr called]
    exact observed_iff.mpr seen
  intro run
  obtain ⟨y,built,rest⟩ := Assign.bind_some_iff.mp run
  obtain ⟨⟨answer,t⟩,called,seen⟩ := Assign.bind_some_iff.mp rest
  exact ⟨y,answer,t,RegExpActions.installed built,RegExpActions.resumed called,
    StringIterationError.observed seen,closed (StringIterationError.observed seen) _ _⟩

end JsProof.Test262.RegExpExecError.ErrorFlow
