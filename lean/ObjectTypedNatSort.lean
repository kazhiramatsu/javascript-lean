import ObjectArraySortDecorate
import ObjectArraySearchWindow

/-!
A compact sort on nonnegative integers, justified by the occurrence
ordering of SortIndexedProperties. The key function is supplied by the
caller, which must separately connect it to the actual comparison.
No number or order of implementation comparison calls is fixed here.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Objects.TypedArrays.NatSort
open Values
open ArraySort (Entry Keyer SortKey Ordered decorate order)
open ArraySearch (limit toLength truncate)

abbrev Grade := Nat → Int

def insert (g : Grade) (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y::ys => if g x ≤ g y then x::y::ys else y :: insert g x ys

def sort (g : Grade) : List Nat → List Nat
  | [] => []
  | x::xs => insert g x (sort g xs)

def scalar (big : Bool) (n : Nat) : Value :=
  .primitive (if big then .big (.ofNat n) else .number (.ofNat n))

def key (g : Grade) : Keyer
  | .primitive (.number x) => some (.numeric (g (toLength (truncate x))))
  | .primitive (.big (.ofNat n)) => some (.numeric (g n))
  | _ => none

def index (g : Grade) (big : Bool) (i : Nat) (x : Nat) : Entry :=
  ⟨.numeric (g x),i,scalar big x⟩

def tagged (g : Grade) (big : Bool) (i : Nat) : List Nat → List Entry
  | [] => []
  | x::xs => index g big i x :: tagged g big (i+1) xs

variable {x : Nat} {xs ys : List Nat}

theorem key_at (g : Grade) (big : Bool) (bound : x ≤ limit) :
    key g (scalar big x) = some (.numeric (g x)) := by
  cases big with
  | true => rfl
  | false =>
    change some (SortKey.numeric (g (toLength (truncate (.ofNat x))))) = _
    rw [ArraySearch.length_nat bound]

theorem stamp (g : Grade) (big : Bool) (i : Nat) (bound : ∀ x ∈ xs, x ≤ limit) :
    decorate (key g) i (xs.map (scalar big)) = some (tagged g big i xs) := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,decorate,key_at g big (bound _ (.head _)),
      ih (i+1) (fun n h => bound n (.tail _ h))]
    rfl

inductive Along (g : Grade) (big : Bool) : List Nat → List Entry → Prop where
  | nil : Along g big [] []
  | cons {ys : List Nat} {es : List Entry} {x i : Nat} : Along g big ys es → Along g big (x::ys) (index g big i x::es)

variable {g : Grade} {big : Bool} {es : List Entry}

theorem Along.inserted (same : Along g big xs es) (i x : Nat) :
    Along g big (insert g x xs) (ArraySort.insert (index g big i x) es) := by
  induction same with
  | nil => exact .cons .nil
  | @cons ys rows y j tail ih =>
    rw [insert,ArraySort.insert]
    have relation : ArraySort.le (index g big i x).key (index g big j y).key =
        decide (g x ≤ g y) := rfl
    rw [relation]
    by_cases le : g x ≤ g y
    · rw [ite_eq_left le,ite_eq_left (decide_eq_true le)]
      exact .cons (.cons tail)
    · rw [ite_eq_right le,ite_eq_right (fun h => le (of_decide_eq_true h))]
      exact .cons ih

theorem Along.values (same : Along g big xs es) :
    es.map Entry.value = xs.map (scalar big) := by
  induction same with
  | nil => rfl
  | cons _ ih => rw [List.map_cons,List.map_cons,ih];rfl

theorem aligned (g : Grade) (big : Bool) (i : Nat) (xs : List Nat) :
    Along g big (sort g xs) (order (tagged g big i xs)) := by
  induction xs generalizing i with
  | nil => exact .nil
  | cons x xs ih => exact (ih (i+1)).inserted i x

theorem stable (g : Grade) (big : Bool) (bound : ∀ x ∈ xs, x ≤ limit) :
    Ordered (key g) (xs.map (scalar big)) ((sort g xs).map (scalar big)) := by
  have tags := stamp g big 0 bound
  exact ⟨_,_,tags,ArraySort.ordered (ArraySort.decorated tags).2.1,
    (aligned g big 0 xs).values⟩

theorem unique (big : Bool) (bound : ∀ x ∈ xs, x ≤ limit)
    {vs : List Value} (ordered : Ordered (key g) (xs.map (scalar big)) vs) :
    vs = (sort g xs).map (scalar big) := ordered.unique (stable g big bound)

theorem insert_perm (g : Grade) (x : Nat) (ys : List Nat) : (insert g x ys).Perm (x::ys) := by
  induction ys with
  | nil => exact .refl _
  | cons y ys ih =>
    rw [insert]
    split
    · exact .refl _
    · exact (List.Perm.cons y ih).trans (.swap x y ys)

theorem perm (g : Grade) (xs : List Nat) : (sort g xs).Perm xs := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih => exact (insert_perm _ _ _).trans (.cons x ih)

end JsProof.Objects.TypedArrays.NatSort
