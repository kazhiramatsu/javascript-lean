import FlowClassExecHeldMethod

/-! Check the saved receiver before reading its lastIndex. The final
    identity assertion sees the result returned by this very request. -/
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

def examine (b : Plan) (x : Row) (r : Reply) : Code Unit := .read fun h =>
  (expectTrue (decide (captured b.capture h = some (.object matcherId)))).bind fun _ =>
  (sample matcherId lastKey x.index).bind fun _ =>
    observe r (x.expected b) x.done

theorem examines (b x) : Checks (examine b x) (Checked b x) := by
  intro reply t
  rw [examine,Runs.read_iff,Runs.bind_iff]
  constructor
  · rintro ⟨_,_,first,rest⟩
    obtain ⟨same,rfl⟩ := (Confirms.test ..).run.mp first
    obtain ⟨_,_,read,validate⟩ := Runs.bind_iff.mp rest
    obtain ⟨matchIndex,rfl⟩ := (sample_effect ..).run.mp read
    obtain ⟨seen,rfl⟩ := observe_iff.mp validate
    exact ⟨⟨of_decide_eq_true same,saw_iff.mp matchIndex,seen⟩,rfl⟩
  rintro ⟨ok,rfl⟩
  exact ⟨(),_,(Confirms.test ..).run.mpr ⟨decide_eq_true ok.matcher,rfl⟩,
    .bind ((sample_effect ..).run.mpr ⟨saw_iff.mpr ok.reads,rfl⟩)
      (observe_iff.mpr ⟨ok.identity,rfl⟩)⟩

theorem confirmation {op input} (step : Returned op input phase h r) :
    confirm b x r = some () ↔ Checked b x r := by
  refine ⟨confirmed step,?_⟩
  intro ok
  obtain ⟨d,read,same⟩ := ok.reads
  have identity : r.check (x.expected b) x.done = true :=
    Bool.and_eq_true_iff.mpr ⟨decide_eq_true ok.identity.result,decide_eq_true ok.identity.exhausted⟩
  rw [confirm,ok.matcher]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  simp only [guard,ite_true]
  dsimp only [pure,Option.bind_some]
  rw [StringMutation.read_iff.mpr read]
  dsimp only [Option.bind_some]
  rw [identity,same]
  rfl

end JsProof.Test262.RegExpExecReuse.ReuseFlow
