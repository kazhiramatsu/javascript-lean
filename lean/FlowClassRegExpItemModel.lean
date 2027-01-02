import FlowClassRegExpItemChecks
import FlowClassRegExpCursorSetup
import FlowClassRegExpMatchInvoke
import FlowClassRegExpSlot
import Test262RegExpItems

/-! Array-returning matches share the ordinary symbol matcher. Its
    builtin flag getters see the current literal's actual flags. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpItems.ItemFlow
open Objects
open Flow (Runs)
open Flow.Linear (machine effect sequence fetch expectTrue Confirms)
open StringScripts (State World)
open StringScripts.StringFlow (V Code fire fires)
open RegExpCursor (Context prepare Prepared)
open RegExpCursor.CursorFlow (setup setup_iff)
open RegExpMatch.AccessFlow (path_effect resolves)
open Values (Text)

open RegExpCursor.CursorFlow (methods models locked_iff)
open StringFlags.FlagFlow (handler handles)

def table (c : Context) (f : Text) : Flow.PatternActions.Methods State Empty Empty :=
  {methods with getter := handler {slots := [(c.id,f)]}}

theorem table_valid (c f) :
    Flow.PatternActions.Models machine (table c f) (driver c f).native :=
  ⟨models.conversion,handles _,models.setter⟩

def matchPlan (c : Context) (f : Text) :=
  Flow.PatternProtocol.install (table c f) (driver c f).native c.slots StringMatchIterator.builtinExec

theorem match_models (c f) :
    Flow.PatternProtocol.Models machine (matchPlan c f) (driver c f).ops.exec :=
  Flow.PatternProtocol.installed (table_valid c f) _ _

def invoke (c : Context) (p : Program) :=
  Flow.MatchSchedule.invoke (matchPlan c p.source.flags) fire (driver c p.source.flags).ops
    (.object c.id) (input p)

theorem invoked {c p h out t} :
    Runs machine (invoke c p) h out t ↔
      Objects.RegExpMatches.Executed (driver c p.source.flags).ops h (.object c.id)
        (input p) (out,t) :=
  Flow.MatchSchedule.invoked (lib := (driver c p.source.flags).ops)
    (match_models c p.source.flags) fires

theorem prepared_iff {h i op t} :
    prepare h i op = some t ↔ Prepared h i op t := by
  cases op with
  | clean => exact Option.some.injEq .. |>.to_iff
  | given => exact RegExpMatch.AccessFlow.assigned
  | lock => exact locked_iff

end JsProof.Test262.RegExpItems.ItemFlow
