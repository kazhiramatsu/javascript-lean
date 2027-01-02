import FlowClassRegExpCellTarget

/-! Allocate the new receiver before updating the binding. The update is
    an ordinary Set on the global, guarded by its exact old descriptor. -/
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

def publish (k : String) (old : Objects.Value) (p : α) (i : ObjectId) : ProgramCode α Unit :=
  if i ≠ globalId ∧ old ≠ .object i then
    (storage.embed (Flow.ScriptCell.reassign fire globalId (key k) old (.object i))).bind fun _ =>
      .read fun t => .write {t with current := some (p,i)} (.done ())
  else .blocked "receiver already present"

def bind (m : Language α) (name : Option String) (x : Literal) : ProgramCode α Unit :=
  fetch name fun k => .read fun r =>
    (table.embed (createPlan m x)).bind fun a => publish k (prior r) a.1 a.2

theorem written {k old p i} {r t : Frame α} :
    Runs machine (publish k old p i) r () t ↔
    i ≠ globalId ∧ old ≠ .object i ∧
      ∃ h, GlobalVar.write globalId r.realm.heap (key k) old (.object i) = some h ∧
        t = ⟨{r.realm with heap := h},some (p,i)⟩ := by
  rw [publish]
  by_cases fresh : i ≠ globalId ∧ old ≠ .object i
  · rw [ite_eq_left fresh,Runs.bind_iff]
    constructor
    · rintro ⟨_,_,step,done⟩
      obtain ⟨h,changed,rfl⟩ := storage.frame.mp step
      rw [Runs.read_iff,Runs.write_iff] at done
      cases done
      exact ⟨fresh.1,fresh.2,h,(Flow.ScriptCell.reassigned fires).mp changed,rfl⟩
    rintro ⟨_,_,h,changed,rfl⟩
    exact ⟨_,_,storage.frame.mpr ⟨h,(Flow.ScriptCell.reassigned fires).mpr changed,rfl⟩,
      .read (.write .done)⟩
  rw [ite_eq_right fresh]
  exact ⟨fun no => (by cases no),fun ⟨x,y,_⟩ => False.elim (fresh ⟨x,y⟩)⟩

theorem bind_iff {name x r t} : Runs machine (bind m name x) r () t ↔ assign m r name x = some t := by
  cases name with
  | none => exact ⟨fun no => (by cases no),fun no => (by cases no)⟩
  | some k =>
    rw [bind,fetch,Runs.read_iff,Runs.bind_iff,assign]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    constructor
    · rintro ⟨⟨p,i⟩,_,allocation,update⟩
      obtain ⟨u,created,rfl⟩ := table.frame.mp allocation
      obtain ⟨fresh,new,h,changed,rfl⟩ := written.mp update
      erw [create_iff.mp created]
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      rw [ite_eq_left ⟨fresh,new⟩]
      erw [changed]
      rfl
    intro ran
    obtain ⟨⟨p,i,u⟩,created,more⟩ := Assign.bind_some_iff.mp ran
    dsimp only at more
    by_cases good : i ≠ globalId ∧ prior r ≠ .object i
    · rw [ite_eq_left good] at more
      obtain ⟨h,changed,last⟩ := Assign.bind_some_iff.mp more
      cases last
      exact ⟨(p,i),_,table.frame.mpr ⟨u,create_iff.mpr created,rfl⟩,
        written.mpr ⟨good.1,good.2,h,changed,rfl⟩⟩
    rw [ite_eq_right good] at more
    cases more

end JsProof.Test262.RegExpCell.CellFlow
