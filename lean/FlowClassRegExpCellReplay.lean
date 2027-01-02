import FlowClassRegExpCellRescope

/-! Rebuild every prefix with the active flag table. The position, payload
    of the global binding and all object identities agree after every row. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpCell.CellFlow
open Objects
open Values (Text)
open StringScripts (World)
open StringScripts.StringFlow (fire fires Code)
open StringFlags (Scope Realm)
open RegExpSetSite (Language Literal createRx)
open RegExpSetSite.SiteFlow (Engine Models codePoint codePoint_models evaluate evaluate_iff
  observed_iff createPlan create_iff reconstruct)
open RegExpMatch.AccessFlow (check_effect checked)
open RegExpCursor.CursorFlow (methods models)
open RegExpCursor (Method)
open RegExpSteps (ops)
open Flow (Runs)
open Flow.Linear (machine sequence effect effect_of_implements Cell fetch)
variable {α : Type} {m : Language α} {exe : Engine α}
open RegExpBirth.BirthFlow (reserve reserved)
open RegExpIterator (globalId)
open PrimitiveHome (key)
open RegExpModifier (initial)

theorem target_again {r name x p i t} (seen : Target m r name x p i t) (scope : Scope) :
    ∃ endScope, target m (rescope r scope) name x = some (p,i,rescope t endScope) := by
  cases seen with
  | binding got =>
    refine ⟨scope,?_⟩
    have found : resolve (rescope r scope) name = some (p,i) := resolve_iff.mpr got
    rw [target,found]
    rfl
  | inline enter =>
    rename_i lit _
    refine ⟨RegExpModifier.ModifierFlow.scopeAfter scope i lit.flags,?_⟩
    rw [target]
    erw [reconstruct enter scope]
    rfl

theorem one_again {r name c t} (hit : Step m name r c t) (scope : Scope) :
    ∃ last, step m name (rescope r scope) c = some (rescope t last) := by
  cases hit with
  | assign made => exact bind_again made scope
  | position changed => exact ⟨scope,position_again changed scope⟩
  | inspect chosen seen =>
    obtain ⟨last,got⟩ := target_again chosen scope
    refine ⟨last,?_⟩
    rw [step,got]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    erw [inspected_iff.mpr seen]
    rfl

theorem replay (ok : Models exe m) {name r cs t} (ran : Ran m name r cs t) (scope : Scope) :
    ∃ last, Trace m exe name (rescope r scope) cs (rescope t last) := by
  induction ran generalizing scope with
  | done => exact ⟨scope,(trace_iff ok).mpr rfl⟩
  | more first _ ih =>
    obtain ⟨nextScope,replayFirst⟩ := one_again first scope
    obtain ⟨last,rest⟩ := ih nextScope
    refine ⟨last,(trace_iff ok).mpr ?_⟩
    rw [execute,replayFirst]
    exact (trace_iff ok).mp rest

end JsProof.Test262.RegExpCell.CellFlow
