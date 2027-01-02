import FlowClassExecHeldHistory

/-! The script fixes the getter and method before the first next
    request and transfers the resulting heap to every subsequent row. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpExecReuse.ReuseFlow
open Objects
open Values (Text)
open Flow (Runs)
open Flow.Linear (machine effect sequence expectTrue Confirms)
open Flow.ResultAllocation (Padding)
open RegExpExec (Phase lastKey)
open RegExpActions (Reply Handler Installed Returned Created Input)
open RegExpActions.ActionFlow (update update_iff installed_iff)
open RegExpActions.TurnFlow (Checks command command_iff)
open RegExpActions.AdvanceFlow (observe observe_iff)
open RegExpSteps.StepFlow (Schedule)
open RegExpArray.ArrayFlow (sample sample_effect saw_iff)
open RegExpContext.ContextFlow (heapCell)
open RegExpWord (matcherId)
open RegExpIterator (initial)
open StringScripts (World State proto)
open StringScripts.StringFlow (V Code allocate operand operand_effect fires)
variable {h t : World} {x : Row} {s : Text} {r : Reply} {b : Plan} {stream : Stream}
  {p : Program} {phase : Phase} {pad : Padding}

def scriptPlan (p : Program) (pads : Schedule) : RegExpContext.ContextFlow.Plan Unit :=
  (expectTrue (Strings.allowed p.converted)).bind fun _ =>
  (build p).bind fun plan =>
  (update (.callback plan.capture)).bind fun handler =>
    heapCell.embed (RegExpActions.TurnFlow.walk
      (turn ⟨p.input,plan,p.converted,handler⟩) (fun _ => true) pads .active p.rows)

def Trace (p : Program) (pads : Schedule) (t : World) :=
  ∃ r, Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (scriptPlan p pads) initial)
    (Flow.VM.start (.done ()) r) ∧ r.heap = t

theorem trace_iff {pads} :
    Trace p pads t ↔
      let plan := prepare p.input p.saved
      Created p.input ∧ Text.Representable p.converted ∧
        ∃ handler, Installed plan.source (.callback plan.capture) handler ∧
          History ⟨p.input,plan,p.converted,handler⟩ pads .active handler.realm.heap p.rows t := by
  constructor
  · rintro ⟨_,trace,rfl⟩
    obtain ⟨_,_,check,rest⟩ := Runs.bind_iff.mp (Flow.VM.execution_iff.mp trace)
    obtain ⟨valid,rfl⟩ := (Confirms.test ..).run.mp check
    obtain ⟨plan,_,first,tail⟩ := Runs.bind_iff.mp rest
    obtain ⟨created,rfl,rfl⟩ := built.mp first
    obtain ⟨y,_,modified,done⟩ := Runs.bind_iff.mp tail
    obtain ⟨installed,rfl⟩ := update_iff.mp modified
    obtain ⟨_,ran,rfl⟩ := heapCell.frame.mp done
    exact ⟨created,Strings.allowed_iff.mp valid,y,installed,Flow.VM.execution_iff.mpr ran⟩
  rintro ⟨created,valid,y,installed,history⟩
  exact ⟨{y.realm with heap := t},Flow.VM.execution_iff.mpr
    (.bind ((Confirms.test ..).run.mpr ⟨Strings.allowed_iff.mpr valid,rfl⟩)
    (.bind (built.mpr ⟨created,rfl,rfl⟩)
    (.bind (update_iff.mpr ⟨installed,rfl⟩)
      (heapCell.frame.mpr ⟨t,Flow.VM.execution_iff.mp history,rfl⟩)))),rfl⟩

theorem exact_trace :
    Trace p [] t ↔
      (Strings.allowed p.input.subject && Strings.allowed p.converted) = true ∧
      execute p = some t := by
  rw [trace_iff,Bool.and_eq_true,RegExpIterator.CloneFlow.created_iff,Strings.allowed_iff
    (s := p.converted),execute]
  constructor
  · rintro ⟨ok,valid,handler,installed,history⟩
    refine ⟨⟨ok,valid⟩,?_⟩
    dsimp only
    rw [installed_iff.mpr installed]
    exact canonical_history.mp history
  rintro ⟨⟨ok,valid⟩,done⟩
  obtain ⟨handler,setup,ran⟩ := Assign.bind_some_iff.mp done
  exact ⟨ok,valid,handler,installed_iff.mp setup,canonical_history.mpr ran⟩

end JsProof.Test262.RegExpExecReuse.ReuseFlow
