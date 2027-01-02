import FlowClassRegExpCellAssign

/-! The selected receiver can be an inline literal. It need not be the
    current binding. Only its heap effects are returned to the next command. -/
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

def command (m : Language α) (exe : Engine α) (name : Option String) :
    Command → ProgramCode α Unit
  | .assign x => bind m name x
  | .position n => writeIndex name n
  | .inspect x q =>
    (select m name x).bind fun a => storage.embed (query exe a.1 a.2 q)

theorem command_iff (ok : Models exe m) {name r c t} :
    Runs machine (command m exe name c) r () t ↔ step m name r c = some t := by
  cases c with
  | assign => exact bind_iff
  | position => exact position_iff
  | inspect x q =>
    rw [command,step,Runs.bind_iff]
    constructor
    · rintro ⟨⟨p,i⟩,u,selected,checked⟩
      obtain ⟨h,read,rfl⟩ := storage.frame.mp checked
      rw [select_iff.mp selected]
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      erw [(query_result ok).mp read]
      rfl
    intro ran
    obtain ⟨⟨p,i,u⟩,selected,rest⟩ := Assign.bind_some_iff.mp ran
    obtain ⟨h,read,last⟩ := Assign.bind_some_iff.mp rest
    cases last
    exact ⟨(p,i),u,select_iff.mpr selected,storage.frame.mpr ⟨h,(query_result ok).mpr read,rfl⟩⟩

theorem preserved (ok : Models exe m) {name r c t}
    (ran : Runs machine (command m exe name c) r () t)
    (query : ∀ x, c ≠ .assign x) : t.current = r.current := by
  cases c with
  | assign => exact False.elim (query _ rfl)
  | position =>
    obtain ⟨_,_,_,keep,_⟩ := positioned ((command_iff ok).mp ran)
    exact keep
  | inspect =>
    obtain ⟨⟨_,_⟩,_,got,read⟩ := Runs.bind_iff.mp ran
    obtain ⟨_,_,rfl⟩ := storage.frame.mp read
    exact (targeted (select_iff.mp got)).kept

end JsProof.Test262.RegExpCell.CellFlow
