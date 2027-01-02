import FlowClassRegExpDirectional
import FlowClassRegExpDynamic
import FlowClassStringFlagProtocol
import FlowClassStringPatternCall
import FlowClassRegExpCall
import Test262RegExpDirectionalCall

/-! Two related method tables. The native table reads the receiver's flags.
    The public table additionally looks up the receiver's pattern slot on exec. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpDirectional.DirectionFlow
open Objects
open Flow (Runs)
open Flow.Effect (Implements)
open Flow.Linear (effect sequence fetch expectTrue Confirms machine)
open Flow.NormalResult (require require_iff)
open Values (Text Datum)
open StringScripts (State World)
open StringScripts.StringFlow (V Code OutcomeCode fire)
open RegExpDirections (Rule)
open RegExpTemplate (text)

def base (x : Frame) :=
  {RegExpCursor.CursorFlow.methods with getter := StringFlags.FlagFlow.handler x.scope}

theorem base_models (x) :
    Flow.PatternActions.Models machine (base x) (native x) :=
  ⟨RegExpCursor.CursorFlow.models.conversion,StringFlags.FlagFlow.handles _,
    RegExpCursor.CursorFlow.models.setter⟩

def engine (x : Frame) (p : Rule) :=
  Flow.PatternProtocol.Dynamic.install (Flow.PatternActions.find (base x) (native x))
    (base x) (slots x p) StringMatchIterator.builtinExec

theorem engine_models (x p) :
    Flow.PatternProtocol.Models machine (engine x p) (library x p).exec :=
  Flow.PatternProtocol.Dynamic.installed (base_models x) (run := RegExpDirections.run)
    (Flow.PatternActions.find_iff (base_models x)) (slots x p) StringMatchIterator.builtinExec

def symbol (x : Frame) (p : Rule) (fn recv : V) : List V → OutcomeCode V
  | [arg] => if fn = .object StringFlags.matcher then
      Flow.MatchSchedule.invoke (engine x p) fire (library x p) recv arg
    else .blocked "unregistered method"
  | _ => .blocked "argument list"

theorem symbol_iff (x p fn recv args) :
    Implements machine (symbol x p fn recv args)
      (fun h => dispatch x p h fn recv args) := by
  intro h out t
  rcases args with _|⟨arg,_|tail⟩ <;> try exact Implements.blocked _
  dsimp only [symbol,dispatch]
  by_cases found : fn = .object StringFlags.matcher
  · rw [ite_eq_left found,ite_eq_left found,Objects.RegExpMatches.run_iff]
    exact Flow.MatchSchedule.invoked (lib := library x p) (engine_models x p) (base_models x).setter
  rw [ite_eq_right found,ite_eq_right found]
  exact Implements.blocked _

def matching (x : Frame) (p : Rule) (s : Text) :=
  Flow.StringProtocol.run .es2025 (StringFlags.FlagFlow.table x.scope (symbol x p))
    (protocol x p) (request x s)

theorem matching_iff {x p s h v t} :
    Runs machine (matching x p s) h (.normal (some v)) t ↔ Invoked x p s h v t := by
  have ok : Flow.StringProtocol.Models
      (StringFlags.FlagFlow.table x.scope (symbol x p)) (protocol x p) :=
    StringFlags.FlagFlow.table_models (invoke := dispatch x p) (symbol_iff x p)
  rw [matching,Flow.StringProtocol.run_iff ok]
  exact ⟨invoked,fun hit => Strings.Protocol.run_iff.mpr hit.string⟩

end JsProof.Test262.RegExpDirectional.DirectionFlow
