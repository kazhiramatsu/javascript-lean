import FlowClassRegExpItemsFile
import FlowClassRegExpUnicodeMethod
import Test262RegExpUnicodeMatch

/-! Keep the literal's Unicode matcher and the inherited flag getter
    on the same receiver. Other calls retain the surrounding registry. -/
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

def method (c : Context) (flags : Text) :=
  Flow.PatternActions.unicodeMethods (table c flags) (driver c flags).native c.slots
    StringMatchIterator.builtinExec

theorem method_models (c flags) :
    Flow.PatternProtocol.Models machine (method c flags) (library (driver c flags)).exec :=
  Flow.PatternActions.unicode_installed (table_valid c flags) _ _

def invoke (c : Context) (p : RegExpItems.Program) :=
  Flow.MatchSchedule.invoke (method c p.source.flags) fire (library (driver c p.source.flags))
    (.object c.id) (input p)

theorem invoked {c p h out t} :
    Runs machine (invoke c p) h out t ↔
      Objects.RegExpMatches.Executed (library (driver c p.source.flags)) h (.object c.id)
        (input p) (out,t) :=
  Flow.MatchSchedule.invoked (lib := library (driver c p.source.flags))
    (method_models c p.source.flags) fires

theorem ordinary {c f h} (ready : Native c f h) :
    RegExpUnicode.ordinary (driver c f) c.id h = true := by
  have hit : RegExpExec.get (library (driver c f)).exec h c.id RegExpExec.execKey =
      some (.normal (.object (driver c f).exec),h) := ready.2
  rw [RegExpUnicode.ordinary,hit]
  have found : (driver c f).slots c.id = some c.code := c.branded
  rw [found]
  rfl

end JsProof.Test262.RegExpUnicodeMatch.MatcherFlow
