import FlowClassRegExpSplitHooks
import FlowClassRegExpCallbackInstall

/-! Run the registered exec closure in the splitter heap. Accesses to
    lastIndex use the computed setter and getter identities. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpSplitDynamic.SplitFlow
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

open RegExpProtocol.ProtocolFlow (matcher matcher_models)
open RegExpCallback.CallbackFlow (Handler table)

def invoke (b : Body) : Handler := fun self args =>
  executePlan ⟨self,args⟩ b.result b.commands

def engine (b : Machine) (i : ObjectId) :=
  { table (matcher none []) (b.exec i) (invoke b.body) with getter := getHook b i }

theorem engine_models (b i) : Flow.PatternProtocol.Models machine (engine b i) (b.ops i) := by
  have lib := RegExpCallback.CallbackFlow.models (lib := base) (matcher_models none [])
    (b.exec i) (p := invoke b.body) (act := callback b.body) (by
      intro self args h out t
      rw [Flow.Linear.runs_iff]
      rw [invoke,executePlan_effect]
      exact Iff.rfl)
  exact ⟨lib.conversion,gets b i,lib.builtin⟩

end JsProof.Test262.RegExpSplitDynamic.SplitFlow
