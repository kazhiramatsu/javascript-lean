import FlowClassRegExpTemplateReady
import FlowClassRegExpDirectionEngine
import FlowClassRegExpNamedExec
import FlowClassRegExpReplace
import FlowClassStringLoan

/-! Wire replace and replaceAll through the same @@replace implementation.
    The receiver's slot selects the matcher at each dynamic invocation. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpTemplate.TemplateFlow
open Objects
open Flow (Runs)
open Flow.Effect (Implements)
open Flow.Linear (effect sequence machine fetch expectTrue Confirms isolate)
open Values (Text)
open StringScripts (State World)
open StringScripts.StringFlow (V Code OutcomeCode fire fires allocate)
open RegExpMatch.AccessFlow (check_effect checked resolves assign)
open RegExpModifier.ModifierFlow (write_effect pending)
open RegExpModifier.CompileFlow (beginSyntax begin_effect)

def base (x : Frame) :=
  {RegExpCursor.CursorFlow.methods with getter := StringFlags.FlagFlow.handler x.scope}

theorem base_models (x) : Flow.PatternActions.Models machine (base x) (native x) :=
  ⟨RegExpCursor.CursorFlow.models.conversion,StringFlags.FlagFlow.handles _,
    RegExpCursor.CursorFlow.models.setter⟩

def engine (x : Frame) :=
  Flow.PatternProtocol.Dynamic.install (Flow.PatternActions.named (base x) (native x))
    (base x) x.slots StringMatchIterator.builtinExec

theorem engine_models (x) : Flow.PatternProtocol.Models machine (engine x) (library x).exec :=
  Flow.PatternActions.named_installed (base_models x) x.slots StringMatchIterator.builtinExec

def symbol (x : Frame) (fn recv : V) : List V → OutcomeCode V
  | [s,t] => if fn = .object StringFlags.replace then
      Flow.ReplacementSchedule.replace (engine x) fire (library x)
        RegExpReplace.unboxed RegExpSubstitution.budget recv s t
    else .blocked "unregistered symbol method"
  | _ => .blocked "expected subject and template"

theorem symbol_iff (x fn recv args) :
    Implements machine (symbol x fn recv args) (fun h => dispatch x h fn recv args) := by
  intro h out t
  rcases args with _|⟨a,_|⟨b,_|_⟩⟩ <;> try exact Implements.blocked _
  dsimp only [symbol,dispatch]
  by_cases yes : fn = .object StringFlags.replace
  · rw [ite_eq_left yes,ite_eq_left yes]
    exact Flow.ReplacementSchedule.replace_iff (lib := library x) (engine_models x) fires
      RegExpReplace.unboxed RegExpSubstitution.budget recv a b
  rw [ite_eq_right yes,ite_eq_right yes]
  exact Implements.blocked _

def methods (x : Frame) := StringFlags.FlagFlow.table x.scope (symbol x)

theorem models (x) : Flow.StringProtocol.Models (methods x) (protocol x) :=
  StringFlags.FlagFlow.table_models (invoke := dispatch x) (symbol_iff x)

end JsProof.Test262.RegExpTemplate.TemplateFlow
