import Test262IntlNumberSpanEndpoints
import Test262IntlNumberSpanRead
import Test262IntlNumberSpanZip
import ObjectIntlNumberSpanRange

/-!
Read both arguments, retain exact values, partition, then run the
entire comparison before the next range is formatted. The comparison
sequence is parameterized by every incoming initialized store.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlNumberSpan
open Values Objects


open Classes (Store)
open Intl.NumberSpan (Site Plan Item Prepared partition ready render)

def matchesResult (parts : Bool) (ps : List Item) : Want → Bool
  | .text s => !parts && decide (render ps = s)
  | .parts xs => parts && decide (ps = xs)

def trial (parts : Bool) (l : Site) (c : Call) :=
  match convert c.values with
  | some (x,y) =>
    match partition l c.form x y with
    | some ps => matchesResult parts ps c.expected
    | none => false
  | none => false

def verify (parts : Bool) (p : Program) :=
  !p.calls.isEmpty && p.calls.all (trial parts p.site)

inductive Tested : Bool → List Item → Want → Store → Store → Prop where
  | text : Tested false ps (.text (render ps)) h h
  | parts : Zipped h ps u → Tested true ps (.parts ps) h u

theorem tested {parts ps want} (ok : matchesResult parts ps want = true)
    (small : ps.length ≤ Arrays.maxLength) (h : Store) : ∃ u, Tested parts ps want h u := by
  cases want with
  | text s =>
    rw [matchesResult,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at ok
    obtain ⟨rfl,rfl⟩ := ok
    exact ⟨_,.text⟩
  | parts xs =>
    rw [matchesResult,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨rfl,rfl⟩ := ok
    obtain ⟨_,done⟩ := zipped small h
    exact ⟨_,.parts done⟩

structure Observed (parts : Bool) (l : Site) (c : Call) (h u : Store) : Prop where
  checked : ∃ x y ps, Converted c.values x y ∧ Prepared l c.form x y ps ∧
    Tested parts ps c.expected h u

theorem observed {parts l c} (ok : trial parts l c = true) (h : Store) :
    ∃ u, Observed parts l c h u := by
  cases converted : convert c.values with
  | none => rw [trial,converted] at ok;cases ok
  | some pair =>
    obtain ⟨x,y⟩ := pair
    rw [trial,converted] at ok
    dsimp only at ok
    cases response : partition l c.form x y with
    | none => rw [response] at ok;cases ok
    | some ps =>
      rw [response] at ok
      have run := ready response
      obtain ⟨_,test⟩ := tested ok run.count h
      exact ⟨_,⟨x,y,ps,exactAmount converted,run,test⟩⟩

inductive Complete (parts : Bool) (l : Site) : List Call → Store → Store → Prop where
  | done : Complete parts l [] h h
  | next : Observed parts l c h t → Complete parts l cs t u → Complete parts l (c::cs) h u

def Passed (parts : Bool) (p : Program) :=
  p.calls.isEmpty = false ∧ ∀ h, ∃ u, Complete parts p.site p.calls h u

theorem verified {parts p} (ok : verify parts p = true) : Passed parts p := by
  rw [verify,Bool.and_eq_true,Bool.not_eq_true'] at ok
  refine ⟨ok.1,?_⟩
  have rest := ok.2
  clear ok
  intro h
  generalize p.calls = cs at *
  induction cs generalizing h with
  | nil => exact ⟨_,.done⟩
  | cons c cs ih =>
    rw [List.all_cons,Bool.and_eq_true] at rest
    obtain ⟨next,success⟩ := observed rest.1 h
    obtain ⟨u,more⟩ := ih next rest.2
    exact ⟨u,.next success more⟩

end JsProof.Test262.IntlNumberSpan
