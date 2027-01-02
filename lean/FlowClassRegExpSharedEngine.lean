import FlowClassRegExpSharedObserve
import FlowClassRegExpSlot
import FlowClassStringFlagGetter
import Test262RegExpMatches

/-! Install the script conversion registry alongside builtin exec. The match family overrides the property reader with a slot-aware flag getter. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpProtocol.ProtocolFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine fetch insist expectTrue Confirms)
open StringScripts (World State getter proto)
open StringScripts.StringFlow (Code V OutcomeCode tick tick_effect fire fires get raise)
open RegExpMatch.AccessFlow (path path_effect resolves)
open RegExpArray.ArrayFlow (create create_effect)
open StringCast (Registry Frame Fields)
open StringCast.CastFlow (loadPlan loadPlan_iff)
open Values (Text)

open StringMatchIterator (builtinExec)
open Flow.PatternProtocol (Methods Models)
open StringFlags.FlagFlow (handler handles)

def base (ms : Registry) : Flow.PatternActions.Methods State Empty Empty :=
  ⟨StringCast.CastFlow.conversion ms,fire,fire⟩

theorem base_models (ms) :
    Flow.PatternActions.Models machine (base ms) (RegExpThrow.ops ms) :=
  ⟨StringCast.CastFlow.models ms,fires,fires⟩

def engine (src : Option Instance) (ms : Registry) : Methods State Empty Empty :=
  Flow.PatternProtocol.install (base ms) (RegExpThrow.ops ms) (RegExpQuery.slots src) builtinExec

theorem engine_models (src ms) : Models machine (engine src ms) (RegExpQuery.ops src ms) :=
  Flow.PatternProtocol.installed (base_models ms) (RegExpQuery.slots src) builtinExec

def matcher (src : Option Instance) (ms : Registry) : Methods State Empty Empty :=
  {engine src ms with getter := handler (RegExpMatches.scope src)}

theorem matcher_models (src ms) :
    Models machine (matcher src ms) (RegExpMatches.ops src ms).exec :=
  ⟨(engine_models src ms).conversion,handles (RegExpMatches.scope src),
    (engine_models src ms).builtin⟩

end JsProof.Test262.RegExpProtocol.ProtocolFlow
