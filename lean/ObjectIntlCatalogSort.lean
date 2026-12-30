import ObjectIntlCatalog
import ObjectArraySortDecorate
import ObjectIntlCanonicalResult

/-!
A shared proof for the six public lists. A strictly ordered list
of strings is a fixed point of the stable UTF-16 sort. The result does
not depend on the order in which comparison calls are made.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Catalogue
open Values (Text)
open Locales (text)
open ArraySort (decorate)
def keys : Value → Option ArraySort.SortKey
  | .primitive (.text x) => some (.text x)
  | _ => none

def Earlier (x y : Text) := ArraySort.lex x y = true ∧ x ≠ y
def Sorted (xs : List Text) := xs.Pairwise Earlier

def stamped : Nat → List Text → List ArraySort.Entry
  | _,[] => []
  | i,x::xs => ⟨.text x,i,text x⟩::stamped (i+1) xs

theorem decorate_stamped (i : Nat) (xs : List Text) :
    decorate keys i (xs.map text) = some (stamped i xs) := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,decorate,ih]
    rfl

theorem ordered {xs : List Text} (sorted : Sorted xs) (i : Nat) :
    ArraySort.order (stamped i xs) = stamped i xs := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    have head := List.pairwise_cons.mp sorted
    rw [stamped,ArraySort.order,ih head.2]
    cases xs with
    | nil => rfl
    | cons y ys =>
      have before := (head.1 y (.head _)).1
      rw [stamped,ArraySort.insert]
      exact ite_eq_left before

theorem values (i : Nat) (xs : List Text) :
    (stamped i xs).map ArraySort.Entry.value = xs.map text := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih => rw [stamped,List.map_cons,ih,List.map_cons]

theorem sorted_unchanged {xs : List Text} (sorted : Sorted xs) :
    ArraySort.sorted keys (xs.map text) = some (xs.map text) := by
  rw [ArraySort.sorted,decorate_stamped,Option.map_some,ordered sorted,values]

theorem unique_result {xs : List Text} {out : List Value} (sorted : Sorted xs)
    (outcome : ArraySort.Ordered keys (xs.map text) out) : out = xs.map text :=
  outcome.unique (ArraySort.sorted_iff.mp (sorted_unchanged sorted))

end JsProof.Objects.Intl.Catalogue
