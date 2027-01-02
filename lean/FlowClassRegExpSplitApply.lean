import FlowClassRegExpSplitExact
import Test262RegExpSplitDynamic

/-! Reconstruct the outcome accepted by a borrowed symbolic split. A
    thrown object must have the constructor observed at the failing heap. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpProtocol.ProtocolFlow
open Objects
open Flow (Runs)
open Flow.Linear (machine effect sequence fetch insist expectTrue Confirms)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate (receiving changed)
open Flow.Linear.Commands (receipt)
open StringScripts (World State proto)
open StringScripts.StringFlow (V Code OutcomeCode fire fires allocate raise)
open RegExpClosures (write localVar read_back)
open RegExpMatch.AccessFlow (path path_effect resolves)
open Values (Text Datum)

theorem inspected {e reply t} (seen : Observed e reply t) :
    inspect e reply = some t := by
  cases seen with
  | typeError ok => cases ok; rfl
  | raised ok =>
    cases ok with
    | raised seen =>
      rw [inspect,StringIterationError.matchesError,ite_eq_left rfl,
        StringMutation.read_iff.mpr seen]
      rfl
  | ignore => rfl
  | same eq => rw [inspect,ite_eq_left eq]
  | nonNull ne => rw [inspect,ite_eq_right ne]

end JsProof.Test262.RegExpProtocol.ProtocolFlow
