import FlowLinear
import Test262ModuleMissingLoad

/-!
Walk through valid sources with an explicit visited list. Only the
absence of a requested file yields a missing name. Invalid records,
incomplete fuel and a complete walk yield no such witness.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.MissingSearch
open Test262 Test262.ModuleMissing
open Flow.Linear (effect machine)
open Flow (Runs)
open Modules (Table)

variable {db : Table} {seen todo : List String} {x y : String} {n : Nat}

def locate (db : Table) : Nat → List String → Flow.Linear.Code (List String) String
  | 0,_ => .blocked "incomplete module load"
  | _+1,[] => .blocked "no missing dependency"
  | n+1,x::xs => .read fun seen =>
    if seen.contains x then locate db n xs else
    match Modules.findSource x db with
    | none => .done x
    | some (.invalid _) => .blocked "invalid module differs from missing file"
    | some (.valid m) => .write (x::seen) (locate db n (Modules.requests m ++ xs))

theorem located (db : Table) (n : Nat) (seen todo : List String) :
    (effect (locate db n todo) seen).map Prod.fst = absent db n seen todo := by
  induction n generalizing seen todo with
  | zero => rfl
  | succ n ih =>
    cases todo with
    | nil => rfl
    | cons name rest =>
      rw [locate,effect,absent]
      split
      · exact ih _ _
      · cases Modules.findSource name db with
        | none => rfl
        | some source =>
          cases source with
          | valid => exact ih _ _
          | invalid => rfl

def Found (db : Table) (n : Nat) (seen todo : List String) (x : String) :=
  ∃ visited, Runs machine (locate db n todo) seen x visited

theorem found_iff : Found db n seen todo x ↔ absent db n seen todo = some x := by
  rw [← located]
  constructor
  · rintro ⟨_,run⟩; rw [Flow.Linear.runs_iff.mp run]; rfl
  · intro h
    cases hit : effect (locate db n todo) seen with
    | none => rw [hit] at h; contradiction
    | some p =>
      obtain ⟨name,visited⟩ := p
      rw [hit] at h
      cases h
      exact ⟨visited,Flow.Linear.runs_iff.mpr hit⟩

theorem missing_iff : (∃ n, Found db n seen todo x) ↔ Missing db seen todo x := by
  constructor
  · rintro ⟨n,h⟩; exact witness (found_iff.mp h)
  · intro h
    induction h with
    | here unseen no =>
      exact ⟨1,found_iff.mpr (by simp only [absent,unseen,Bool.false_eq_true,ite_false,no])⟩
    | skip old _ ih =>
      obtain ⟨n,h⟩ := ih
      exact ⟨n+1,found_iff.mpr (by rw [absent,ite_eq_left old]; exact found_iff.mp h)⟩
    | visit unseen hit _ ih =>
      obtain ⟨n,h⟩ := ih
      exact ⟨n+1,found_iff.mpr (by
        simp only [absent,unseen,Bool.false_eq_true,ite_false,hit]
        exact found_iff.mp h)⟩

theorem unique (a : Missing db seen todo x) (b : Missing db seen todo y) : x = y := by
  induction a with
  | here fresh no =>
    cases b with
    | here => rfl
    | skip old => rw [fresh] at old; contradiction
    | visit _ hit => rw [no] at hit; contradiction
  | skip old _ ih =>
    cases b with
    | here fresh | visit fresh => rw [old] at fresh; contradiction
    | skip _ more => exact ih more
  | visit fresh hit _ ih =>
    cases b with
    | here _ no => rw [no] at hit; contradiction
    | skip old => rw [fresh] at old; contradiction
    | visit _ lookup more =>
      rw [lookup] at hit
      cases hit
      exact ih more

def Refuses (db : Table) (name : String) :=
  ∀ {W A : Type} id (body : W → Except Nat A × W) s,
    enter db name id body s = some (.error id,s)

theorem forced {name} (h : Refuses db name) :
    ∃ x, Found db (Modules.loadBudget db) [] [name] x := by
  have safe := h 0 (fun _ : Unit => (.ok (),())) ()
  rw [enter] at safe
  cases eq : absent db (Modules.loadBudget db) [] [name] with
  | some x => exact ⟨x,found_iff.mpr eq⟩
  | none =>
    rw [eq] at safe
    cases linked : Modules.link db name with
    | none => rw [linked] at safe; cases safe
    | some status => rw [linked] at safe; cases status <;> cases safe

theorem bounded_iff {name} :
    Found db (Modules.loadBudget db) [] [name] x ↔ Missing db [] [name] x ∧ Refuses db name := by
  constructor
  · intro m
    have h := found_iff.mp m
    exact ⟨witness h,fun id body s => unchanged h id body s⟩
  · rintro ⟨missing,bad⟩
    obtain ⟨y,h⟩ := forced bad
    cases unique missing (witness (found_iff.mp h))
    exact h

end JsProof.JSCert.Registered.MissingSearch
