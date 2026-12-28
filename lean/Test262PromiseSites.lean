import Test262AsyncEdgeQueue

/-!
A client can require that all declared reaction sites were visited once
for every occurrence. Removing one occurrence at a time checks exactly
multiset equality, independent of the execution order imposed by the FIFO.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 16000

namespace JsProof.Test262.PromiseSites
open Async (Outcome unitResult)

variable {Site : Type} [DecidableEq Site]

def extract (x : Site) : List Site → Option (List Site)
  | [] => none
  | y :: ys => if x = y then some ys else do return y :: (← extract x ys)

def covered : List Site → List Site → Bool
  | [],xs => xs.isEmpty
  | x :: rest,xs =>
    match extract x xs with
    | none => false
    | some remaining => covered rest remaining

theorem extracted {x : Site} {xs ys : List Site} (found : extract x xs = some ys) :
    List.Perm (x :: ys) xs := by
  induction xs generalizing ys with
  | nil => cases found
  | cons y rest ih =>
    rw [extract] at found
    by_cases eq : x = y
    · rw [ite_eq_left eq] at found
      cases found; subst y
      exact List.Perm.refl _
    · rw [ite_eq_right eq] at found
      obtain ⟨_,next,found⟩ := AsyncEdge.bind_some found
      cases found
      exact (List.Perm.swap y x _).trans (.cons y (ih next))

theorem covered_order {actual declared : List Site} (ok : covered actual declared = true) :
    List.Perm actual declared := by
  induction actual generalizing declared with
  | nil =>
    cases declared with
    | nil => exact .nil
    | cons => cases ok
  | cons x rest ih =>
    rw [covered] at ok
    cases h : extract x declared with
    | none => rw [h] at ok; cases ok
    | some remaining =>
      rw [h] at ok
      exact (List.Perm.cons x (ih ok)).trans (extracted h)

theorem extract_exists {x : Site} {xs : List Site} (mem : x ∈ xs) :
    ∃ ys, extract x xs = some ys := by
  induction xs with
  | nil => cases mem
  | cons y ys ih =>
    rw [extract]
    by_cases eq : x = y
    · rw [ite_eq_left eq]
      exact ⟨_,rfl⟩
    · rw [ite_eq_right eq]
      cases mem with
      | head => exact False.elim (eq rfl)
      | tail _ h =>
        obtain ⟨_,found⟩ := ih h
        rw [found]
        exact ⟨_,rfl⟩

theorem covered_iff {seen sites : List Site} : covered seen sites = true ↔ List.Perm seen sites := by
  refine ⟨covered_order,?_⟩
  intro h
  induction seen generalizing sites with
  | nil =>
    cases sites with
    | nil => rfl
    | cons => cases h.length_eq
  | cons x xs ih =>
    obtain ⟨ys,found⟩ := extract_exists (h.mem_iff.mp (List.Mem.head _))
    rw [covered,found]
    exact ih (h.trans (extracted found).symm).cons_inv

end JsProof.Test262.PromiseSites
