import FlowClassRegExpSetMethods

/-! A stand-alone literal leaves the heap from creation unchanged.
    A test observes only the presence of its match and keeps the new heap. -/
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
variable {engine : Engine α}

def evaluate (engine : Engine α) (p : α) (i : ObjectId) : Option (Text × Bool) → Code Unit
  | none => .done ()
  | some (s,yes) =>
    (invoke engine p i s).bind fun
    | .normal answer => expectTrue (decide (answer.isSome = yes))
    | _ => .blocked "abrupt test"

theorem observed_iff {p i h q t} : observe m p i h q = some t ↔ Observed m p i h q t := by
  refine ⟨observed,fun ok => ?_⟩
  cases ok with
  | bare => rfl
  | call hit =>
    rw [observe,test_iff.mpr hit]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    exact ite_eq_left rfl

theorem evaluate_iff (ok : Models engine m) {p i h q t} :
    Runs machine (evaluate engine p i q) h () t ↔ Observed m p i h q t := by
  cases q with
  | none =>
    exact ⟨fun eq => by cases eq; exact .bare,fun all => by cases all; exact .done⟩
  | some pair =>
    rcases pair with ⟨s,yes⟩
    rw [evaluate,Runs.bind_iff]
    constructor
    · rintro ⟨out,_,ran,done⟩
      cases out with
      | normal a =>
        obtain ⟨same,rfl⟩ := (Confirms.test ..).run.mp done
        cases of_decide_eq_true same
        exact .call ((invoke_iff ok).mp ran)
      | _ => cases done
    intro hit
    cases hit with
    | call made => exact ⟨_,_,(invoke_iff ok).mpr made,(Confirms.test ..).run.mpr ⟨decide_eq_true rfl,rfl⟩⟩

end JsProof.Test262.RegExpSetSite.SiteFlow
