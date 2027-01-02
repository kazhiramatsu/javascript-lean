import FlowClassRegExpSetEntry

/-! Method and subject evaluation are common across languages. An engine
    supplies the matching and lastIndex protocol at the final dispatch. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpSetSite.SiteFlow
open Objects
open Flow (Runs)
open Flow.Linear (machine effect sequence expectTrue Confirms effect_of_implements)
open Flow.Effect (Implements)
open StringScripts (World State)
open StringScripts.StringFlow (Code OutcomeCode)
open StringFlags (Realm Scope)
open RegExpModifier (canEnter proto initial)
open RegExpModifier.ModifierFlow (scopeAfter valid_string)
open RegExpModifier.CompileFlow (instantiate instantiate_effect)
open RegExpContext.ContextFlow (heapCell Plan inspectPlan inspect_effect checked_exec_iff)
open RegExpMatch.AccessFlow (check_effect checked)
open RegExpCursor.CursorFlow (methods models)
open RegExpCursor (Method)
open RegExpSteps (ops)
open Values (Text)
variable {α : Type} {m : Language α}

abbrev Engine (α : Type) := α → ObjectId → Text → OutcomeCode RegExpCore.AnswerId

def Models (engine : Engine α) (m : Language α) :=
  ∀ p i s, Implements machine (engine p i s) (fun h => m.run p h i s)

variable {engine : Engine α}

def invoke (engine : Engine α) (p : α) (i : ObjectId) (s : Text) : OutcomeCode RegExpCore.AnswerId :=
  (RegExpMatch.AccessFlow.check (Method.test.lookup i)).bind fun _ =>
    (Flow.PatternActions.text methods.conversion ops.strings (.primitive (.text s))).bind fun
    | .normal a => (inspectPlan i .test).bind fun _ => engine p i a
    | _ => .blocked "abrupt subject conversion"

theorem invoke_effect (ok : Models engine m) (p i s h) :
    effect (invoke engine p i s) h = test m p i s h := by
  rw [invoke,(check_effect ..).thenDo,test]
  cases (Method.test.lookup i).check h
  · rfl
  apply Flow.Linear.Gate.receiving (effect_of_implements
    (Flow.PatternActions.text_iff (ops := ops.strings) models.conversion (.primitive (.text s))) h)
  intro value t
  cases value with
  | normal a => rw [(inspect_effect ..).thenDo,effect_of_implements (ok p i a)]
  | _ => rfl

theorem test_iff {p i s h result} :
    test m p i s h = some result ↔ Tested m p i s h result := by
  refine ⟨tested,?_⟩
  rintro ⟨first,a,t,converted,inspected,hit⟩
  have string : Strings.toText ops.strings h (.primitive (.text s)) = some (.normal a,t) :=
    Strings.coerce_iff.mpr converted
  rw [test,ite_eq_left (checked.mpr first),string]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [ite_eq_left (checked_exec_iff.mpr inspected)]
  exact m.checked.mpr hit

theorem invoke_iff (ok : Models engine m) {p i s h out t} :
    Runs machine (invoke engine p i s) h out t ↔ Tested m p i s h (out,t) := by
  rw [Flow.Linear.runs_iff,invoke_effect ok,test_iff]

end JsProof.Test262.RegExpSetSite.SiteFlow
