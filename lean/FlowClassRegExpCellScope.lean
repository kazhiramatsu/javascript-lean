import FlowClassRegExpCellQuery
import FlowClassRegExpBirthReserve
import FlowClassScriptCellWrite

/-! A frame retains the current matcher across heap operations. Resolve
    both its stored identity and its actual binding at every reference. -/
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

abbrev ProgramCode (α : Type) := Flow.Linear.Code (Frame α)

def table : Cell (Frame α) Realm where
  get r := r.realm
  put r t := {r with realm := t}
  readBack _ _ := rfl
  untouched _ := rfl
  overwrite _ _ _ := rfl

def storage : Cell (Frame α) World where
  get r := r.realm.heap
  put r h := {r with realm := {r.realm with heap := h}}
  readBack _ _ := rfl
  untouched _ := rfl
  overwrite _ _ _ := rfl

def enter (α : Type) : Option String → ProgramCode α Unit
  | none => .done ()
  | some name => table.embed (reserve name)

theorem reserve_iff {r name t} :
    Runs machine (reserve name) r () t ↔ RegExpBirth.declare r name = some t := by
  rw [reserve,RegExpContext.ContextFlow.heapCell.frame,RegExpBirth.declare]
  constructor
  · rintro ⟨h,ran,rfl⟩
    erw [Flow.ScriptCell.reserve_iff.mp ran]
    rfl
  intro done
  obtain ⟨_,hit,last⟩ := Assign.bind_some_iff.mp done
  cases last
  exact ⟨_,Flow.ScriptCell.reserve_iff.mpr hit,rfl⟩

theorem enter_iff {r name t} :
    Runs machine (enter α name) ⟨r,none⟩ () t ↔ Started α r name t := by
  constructor
  · intro ran
    cases name with
    | none => cases ran; exact .none
    | some k =>
      obtain ⟨_,made,rfl⟩ := table.frame.mp ran
      exact .bound (reserved.mp made)
  intro made
  cases made with
  | none => exact .done
  | bound decl => exact table.frame.mpr ⟨_,reserved.mpr decl,rfl⟩

def lookup (name : Option String) : ProgramCode α (α × ObjectId) :=
  fetch name fun k => .read fun r => fetch r.current fun a =>
    (storage.embed (RegExpMatch.AccessFlow.check (RegExpBirth.lookup k a.2))).bind
      fun _ => .done a

theorem lookup_iff {r name p i t} :
    Runs machine (lookup (α := α) name) r (p,i) t ↔ Resolved r name p i ∧ t = r := by
  constructor
  · intro ran
    cases name with
    | none => cases ran
    | some k =>
      rw [lookup,fetch,Runs.read_iff] at ran
      cases got : r.current <;> rw [got,fetch] at ran
      · cases ran
      obtain ⟨_,_,look,done⟩ := Runs.bind_iff.mp ran
      obtain ⟨_,hit,rfl⟩ := storage.frame.mp look
      obtain ⟨yes,rfl⟩ := (check_effect ..).run.mp hit
      cases done
      exact ⟨⟨_,rfl,got,checked.mp yes⟩,rfl⟩
  rintro ⟨⟨k,rfl,got,look⟩,rfl⟩
  rw [lookup,fetch,Runs.read_iff,got,fetch]
  exact .bind (storage.frame.mpr ⟨_,(check_effect ..).run.mpr ⟨checked.mpr look,rfl⟩,rfl⟩) .done

end JsProof.Test262.RegExpCell.CellFlow
