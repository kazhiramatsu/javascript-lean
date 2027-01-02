import FlowClassRegExpCellScope

/-! Inline expressions allocate without rebinding. Reading the current
    variable, including the left side of a lastIndex write, never allocates. -/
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

theorem resolve_iff {r : Frame α} {name p i} :
    resolve r name = some (p,i) ↔ Resolved r name p i := by
  refine ⟨resolved,?_⟩
  rintro ⟨k,rfl,got,look⟩
  rw [resolve,got]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [ite_eq_left (checked.mpr look)]

def select (m : Language α) (name : Option String) : Option Literal → ProgramCode α (α × ObjectId)
  | none => lookup name
  | some x => table.embed (createPlan m x)

theorem select_iff {r name x p i t} :
    Runs machine (select m name x) r (p,i) t ↔ target m r name x = some (p,i,t) := by
  cases x with
  | none =>
    rw [select,lookup_iff,target]
    constructor
    · rintro ⟨got,rfl⟩
      rw [resolve_iff.mpr got]
      rfl
    intro ok
    obtain ⟨⟨_,_⟩,got,last⟩ := Assign.bind_some_iff.mp ok
    cases last
    exact ⟨resolved got,rfl⟩
  | some lit =>
    rw [select,table.frame,target]
    constructor
    · rintro ⟨_,made,rfl⟩
      erw [create_iff.mp made]
      rfl
    intro ok
    obtain ⟨⟨_,_,_⟩,got,last⟩ := Assign.bind_some_iff.mp ok
    cases last
    exact ⟨_,create_iff.mpr got,rfl⟩

theorem write_iff {i k v h t} :
    Runs machine (RegExpMatch.AccessFlow.assign i k v) h () t ↔
      RegExpMatchReject.put h i k v = some t :=
  Flow.VM.execution_iff.symm.trans (Flow.Linear.Commands.trace
    (RegExpMatch.AccessFlow.assign_effect i k v h))

def writeIndex (name : Option String) (n : Nat) : ProgramCode α Unit :=
  (lookup name).bind fun a =>
    storage.embed (RegExpMatch.AccessFlow.assign a.2 RegExpExec.lastKey
      (.primitive (.number (.ofNat n))))

theorem position_iff {r : Frame α} {name n t} :
    Runs machine (writeIndex name n) r () t ↔ position r name n = some t := by
  rw [writeIndex,Runs.bind_iff,position]
  constructor
  · rintro ⟨⟨p,i⟩,_,got,ran⟩
    obtain ⟨found,rfl⟩ := lookup_iff.mp got
    obtain ⟨_,hit,rfl⟩ := storage.frame.mp ran
    rw [resolve_iff.mpr found]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    erw [write_iff.mp hit]
    rfl
  intro ok
  obtain ⟨⟨_,_⟩,got,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,hit,last⟩ := Assign.bind_some_iff.mp rest
  cases last
  exact ⟨_,_,lookup_iff.mpr ⟨resolved got,rfl⟩,
    storage.frame.mpr ⟨_,write_iff.mpr hit,rfl⟩⟩

end JsProof.Test262.RegExpCell.CellFlow
