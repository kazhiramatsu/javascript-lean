import FlowClassExecHeldGetter

/-! Override only getter dispatch. Subsequent calls reuse this method
    table and thread the heap containing all preceding getter effects. -/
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

def methods (stream : Stream) :=
  {RegExpActions.ActionFlow.table stream.handler save with
    getter := getter stream.source stream.text stream.handler.realm.scope}

theorem models (stream) : Flow.PatternProtocol.Models machine (methods stream) stream.request := by
  have method := RegExpActions.ActionFlow.models implements stream.handler
  exact ⟨method.conversion,dispatch stream.source stream.text stream.handler.realm.scope,method.builtin⟩

end JsProof.Test262.RegExpExecReuse.ReuseFlow
