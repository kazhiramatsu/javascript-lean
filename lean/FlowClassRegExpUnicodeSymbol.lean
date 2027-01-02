import FlowClassRegExpUnicodeLibrary
import FlowClassRegExpSharedInvoke
import FlowClassRegExpReplace
import FlowClassRegExpQuery

/-! The search and replacement branches resolve the same engine,
    with the Unicode matcher behind the installed flag accessors. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpUnicodeMatch.MatcherFlow
open Objects
open Flow (Runs)
open Flow.Linear (machine effect sequence fetch expectTrue Confirms)
open StringScripts (State World)
open StringScripts.StringFlow (V Code fire fires)
open RegExpCursor (Context prepare Prepared)
open RegExpCursor.CursorFlow (setup setup_iff)
open RegExpMatch.AccessFlow (path_effect resolves)
open Values (Text)
open RegExpItems (driver input start initial path)
open RegExpItems.ItemFlow (table table_valid Native native existsAt exists_effect present
  goals goals_iff goals_effect prepared_iff)
open RegExpUnicode (library)

open RegExpProtocol.ProtocolFlow (base base_models CallsPlan Implements File file_iff)
open StringCast (Registry)
open StringMatchIterator (builtinExec)

def link (src : Option RegExpProtocol.Instance) (ms : Registry) :=
  let table := Flow.PatternActions.unicodeMethods (base ms) (RegExpThrow.ops ms)
    (RegExpQuery.slots src) builtinExec
  {table with getter := StringFlags.FlagFlow.handler (RegExpMatches.scope src)}

theorem link_models (src ms) :
    Flow.PatternProtocol.Models machine (link src ms) (ops src ms).exec := by
  have yes := Flow.PatternActions.unicode_installed
    (base_models ms) (RegExpQuery.slots src) builtinExec
  exact ⟨yes.conversion,StringFlags.FlagFlow.handles (RegExpMatches.scope src),yes.builtin⟩

def query : CallsPlan := fun src ms =>
  Flow.QuerySchedule.invoke (link src ms) fire (ops src ms).exec

theorem query_iff : Implements query Searched := by
  intro src ms h v arg out t
  exact Flow.QuerySchedule.invoked (link_models src ms) fires

def replace (r : Text) : CallsPlan := fun src ms v arg =>
  Flow.ReplacementSchedule.replace (link src ms) fire (ops src ms) RegExpReplace.unboxed
    RegExpSubstitution.budget v arg (.primitive (.text r))

theorem replace_iff (r : Text) : Implements (replace r) (Replaced r) := by
  intro src ms h v arg out t
  exact Flow.ReplacementSchedule.executed (lib := ops src ms) (link_models src ms) fires

end JsProof.Test262.RegExpUnicodeMatch.MatcherFlow
