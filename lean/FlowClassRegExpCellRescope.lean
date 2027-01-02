import FlowClassRegExpCellProgram

/-! Replay uses the exact heap and binding, even though the old relation
    only constrains the new flag slot. A freshly created regular expression
    cannot double as a global with a mutable enumerable var binding. -/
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

def rescope (r : Frame α) (scope : Scope) : Frame α :=
  {r with realm := {r.realm with scope := scope}}

theorem distinct {h i k old v t}
    (slot : (h : World).node i = some StringFlags.literal)
    (write : GlobalVar.Assigned globalId StringScripts.getter false h k old v t) :
    i ≠ globalId := by
  rintro rfl
  obtain ⟨o,_,found,own,_⟩ := write
  cases Option.some.inj (slot.symm.trans found)
  change (if k = key "lastIndex" then
    some (Descriptor.data (.primitive (.number .posZero)) true false false) else none) =
      some (.data old true true false) at own
  by_cases eq : k = key "lastIndex"
  · rw [ite_eq_left eq] at own; cases own
  rw [ite_eq_right eq] at own; cases own

theorem bind_again {r name x t} (hit : Assigned m r name x t) (scope : Scope) :
    ∃ finalScope, assign m (rescope r scope) name x = some (rescope t finalScope) := by
  obtain ⟨k,p,i,u,rfl,enter,new,current,_,writes,_⟩ := hit
  have fresh := distinct enter.receiver (writes false)
  have visible := (Flow.ScriptCell.reassigned fires).mp
    ((Flow.ScriptCell.assigned fires false).mpr (writes false))
  refine ⟨RegExpModifier.ModifierFlow.scopeAfter scope i x.flags,?_⟩
  rw [assign]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  erw [reconstruct enter scope]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  erw [ite_eq_left ⟨fresh,new⟩,visible]
  dsimp only [Option.bind_some,rescope]
  rw [current]
  rfl

theorem position_again {r : Frame α} {name n t} (hit : Positioned r name n t) (scope : Scope) :
    position (rescope r scope) name n = some (rescope t scope) := by
  obtain ⟨p,i,ref,current,_,write⟩ := hit
  have found : resolve (rescope r scope) name = some (p,i) := resolve_iff.mpr ref
  rw [position,found]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  erw [RegExpMatch.AccessFlow.assigned.mpr write]
  dsimp only [Option.bind_some,rescope]
  rw [current]
  rfl

end JsProof.Test262.RegExpCell.CellFlow
