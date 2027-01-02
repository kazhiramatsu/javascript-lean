import FlowClassExecHeldRead

/-! Expose the individual reply, preserving its phase and heap. No
    new callback is installed between consecutive requests. -/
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

open RegExpActions.TurnFlow (Turn Consistent flexible canonical)

def turn (q : Stream) : Turn Row := fun pad phase x =>
  command (methods q) q.request q.input pad phase (examine q.source x)

theorem consistent (q) : Consistent (turn q) := by
  intro pad phase x h r t hit
  exact ((command_iff (examines ..)).mp hit).2.2

theorem flexible_turn :
    (∃ pad, Runs machine (turn stream pad phase x) h r r.heap) ↔
      Returned stream.request stream.input phase h r ∧ Checked stream.source x r :=
  flexible (models stream) fires (examines stream.source x)

theorem exact_turn :
    Runs machine (turn stream {} phase x) h r r.heap ↔
      RegExpActions.next stream.request stream.input phase h = some r ∧
      confirm stream.source x r = some () := by
  rw [turn,canonical (models stream) fires (examines stream.source x)]
  exact and_congr_right fun hit => (confirmation (RegExpActions.returned hit)).symm

end JsProof.Test262.RegExpExecReuse.ReuseFlow
