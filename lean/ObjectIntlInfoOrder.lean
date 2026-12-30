import ObjectArraySortStable
import ObjectIntlInfoEntries

/-!
ECMA-402 (2026) §§15.5.10 and 15.5.13 promise ascending
UTF-16 order. Sorting a spread or a concat copy of the resulting
dense array cannot change the sequence, for any stable permutation
meeting the ECMA-262 SortIndexedProperties constraints.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Info
open Values (Text)
open ArraySort

abbrev Alphabetical (xs : List Text) := xs.Pairwise (fun x y => lex x y = true)

def rows : Nat → List Text → List Entry
  | _,[] => []
  | i,x::xs => ⟨.text x,i,Locales.text x⟩ :: rows (i+1) xs

theorem project (i : Nat) (xs : List Text) :
    (rows i xs).map Entry.value = xs.map Locales.text := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih => rw [rows,List.map_cons,List.map_cons,ih]

private theorem numbered {e : Entry} {i : Nat} {xs : List Text} (hit : e ∈ rows i xs) :
    i ≤ e.index ∧ ∃ w ∈ xs, e.key = .text w := by
  induction xs generalizing i with
  | nil => cases hit
  | cons x xs ih =>
    rw [rows,List.mem_cons] at hit
    rcases hit with rfl|hit
    · exact ⟨Nat.le_refl _,x,.head _,rfl⟩
    · obtain ⟨low,w,mem,key⟩ := ih hit
      exact ⟨Nat.le_of_succ_le low,w,.tail _ mem,key⟩

theorem idempotent {xs : List Text} (i : Nat) (sort : Alphabetical xs) :
    Stable (rows i xs) (rows i xs) := by
  refine ⟨.refl _,?_⟩
  induction xs generalizing i with
  | nil => exact .nil
  | cons x xs ih =>
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp sort
    rw [rows]
    refine .cons ?_ (ih _ rest)
    intro e hit
    obtain ⟨lt,w,mem,key⟩ := numbered hit
    refine ⟨?_,fun _ => lt⟩
    rw [key]; exact first w mem

theorem sorted_copy {xs : List Text} {ys : List Entry} (ok : Alphabetical xs)
    (stable : Stable (rows 0 xs) ys) : ys.map Entry.value = xs.map Locales.text := by
  rw [stable.unique (idempotent 0 ok),project]

end JsProof.Objects.Intl.Info
