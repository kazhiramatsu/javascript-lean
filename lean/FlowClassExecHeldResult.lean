import FlowClassRegExpTurnPlan
import FlowClassRegExpCompare
import Test262RegExpExecReuse

/-! The single result holder and its getter function are fresh,
    distinct objects. Allocate both before installing the prototype method. -/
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

def reserve (saved : String) : RegExpContext.ContextFlow.Plan Plan :=
  (heapCell.embed (allocate (proto RegExpIterator.functionPrototype))).bind fun fn =>
  (heapCell.embed (allocate (proto 0 [(RegExpExec.zeroKey,
    .accessor (some fn) none true true)]))).bind fun id =>
    .read fun r => .done ⟨fn,⟨saved,id⟩,r⟩

theorem reserved (input : Input) (saved : String) :
    effect (reserve saved) input.create =
      some (prepare input saved,(prepare input saved).source) := by
  rw [reserve,sequence,RegExpMatch.SpeciesFlow.reserve]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [sequence,RegExpMatch.SpeciesFlow.reserve]
  rfl

def build (p : Program) : RegExpContext.ContextFlow.Plan Plan :=
  (RegExpIterator.CloneFlow.launch p.input).bind fun _ => reserve p.saved

theorem built {realm} :
    Runs machine (build p) initial b realm ↔ Created p.input ∧
      b = prepare p.input p.saved ∧ realm = b.source := by
  rw [build,Runs.bind_iff]
  constructor
  · rintro ⟨⟨_,_⟩,_,launched,rest⟩
    obtain ⟨created,rfl,rfl,rfl⟩ := RegExpIterator.CloneFlow.launch_iff.mp launched
    rw [Flow.Linear.runs_iff,reserved] at rest
    cases rest
    exact ⟨created,rfl,rfl⟩
  rintro ⟨created,rfl,rfl⟩
  exact ⟨_,_,RegExpIterator.CloneFlow.launch_iff.mpr ⟨created,rfl,rfl,rfl⟩,
    Flow.Linear.runs_iff.mpr (reserved ..)⟩

end JsProof.Test262.RegExpExecReuse.ReuseFlow
