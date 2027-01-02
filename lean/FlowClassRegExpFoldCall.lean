import FlowClassRegExpFoldCase
import FlowClassRegExpFoldCompile

/-! The ordinary method lookup and test-to-exec transition are unchanged.
    The restricted case-folding compiler supplies the matcher. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
namespace JsProof.Test262.RegExpFold.FoldFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine Confirms expectTrue)
open StringScripts (World)
open StringScripts.StringFlow (Code)
open StringFlags (Realm Scope original)
open RegExpModifier (Source canEnter ctorName proto Query accessor Case initial)
open RegExpModifier.ModifierFlow (in_alphabet pattern_ascii extract valid_string valid_options
  scopeAfter property getter_effect accept)
open RegExpContext.ContextFlow (heapCell Plan)
open RegExpMatch.AccessFlow (check_effect)
open Values (Text Datum)
open RegExpFault (Input)
open RegExpSyntax (Chars)

open RegExpCursor.CursorFlow (methods models)
open RegExpCursor (Method)
open RegExpSteps (ops)
open RegExpCore (AnswerId)
open Objects.RegExpFold (Rule)
open RegExpContext.ContextFlow (inspectPlan inspect_effect checked_exec_iff)
open Flow.Linear.Gate (receiving)
open Flow.Linear (effect_of_implements)
open Flow.PatternActions (text text_iff folded folded_iff)

def run (p : Rule) (i : ObjectId) (m : Method) (v : Datum) :
    Code (Objects.Completion AnswerId) :=
  (RegExpMatch.AccessFlow.check (m.lookup i)).bind fun _ =>
    (text methods.conversion ops.strings (.primitive v)).bind fun
    | .normal s => (inspectPlan i m).bind fun _ => folded methods ops p i s
    | _ => .blocked "abrupt context subject conversion"

theorem run_effect (p i m v h) : effect (run p i m v) h = invoke p i m v h := by
  rw [run,(check_effect _ _).thenDo,invoke]
  cases (m.lookup i).check h
  · rfl
  apply receiving (effect_of_implements
    (text_iff (ops := ops.strings) models.conversion (.primitive v)) h)
  intro value t
  cases value with
  | normal s =>
    rw [(inspect_effect _ _ _).thenDo,effect_of_implements (folded_iff models p i s)]
  | _ => rfl

theorem run_iff {p i m v h out t} :
    Runs machine (run p i m v) h out t ↔ Invoked p i m v h (out,t) := by
  rw [Flow.Linear.runs_iff,run_effect]
  refine ⟨invoked,?_⟩
  rintro ⟨first,s,u,converted,checked,hit⟩
  have string : Strings.toText ops.strings h (.primitive v) = some (.normal s,u) :=
    Strings.coerce_iff.mpr converted
  rw [invoke,ite_eq_left (RegExpMatch.AccessFlow.checked.mpr first),string]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [ite_eq_left (checked_exec_iff.mpr checked)]
  exact Objects.RegExpFold.run_iff.mpr hit

end JsProof.Test262.RegExpFold.FoldFlow
