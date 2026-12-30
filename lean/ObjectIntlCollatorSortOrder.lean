import ObjectArraySortDecorate
import ObjectIntlCompare
import NumberOrder

/-!
ECMA-402 §10.3.3.2. Every fixed Collator gives a total preorder
on strings with non-NaN comparison results. On a finite set of observed
strings, count the strictly earlier occurrences. These ranks give
exactly the same strict ordering and ties. The theorem does not require
ranks for the infinitely many strings outside the input.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.CollatorSort
open Values (Text Number)
open ArraySort (Keyer SortKey)

def beforeOrEqual (compare : Compare.Comparator) (x y : Text) :=
  (compare x y).le (Number.ofNat 0)

structure Order where
  compare : Compare.Comparator
  numeric : ∀ x y, (compare x y).isNaN = false
  sign : ∀ x y, (compare x y).lt (Number.ofNat 0) = !beforeOrEqual compare y x
  total : ∀ x y, beforeOrEqual compare x y = true ∨ beforeOrEqual compare y x = true
  trans : ∀ {x y z}, beforeOrEqual compare x y = true → beforeOrEqual compare y z = true →
    beforeOrEqual compare x z = true

def chars : Value → Text
  | .primitive (.text s) => s
  | _ => []

def le (o : Order) (x y : Value) := beforeOrEqual o.compare (chars x) (chars y)
def less (o : Order) (x y : Value) := !(le o y x)

variable {o : Order} {x y z : Value} {xs : List Value}

theorem total (o : Order) (x y) : le o x y = true ∨ le o y x = true :=
  o.total _ _

theorem le_of_less (h : less o x y = true) : le o x y = true := by
  rcases total o x y with yes|no
  · exact yes
  · rw [less,no] at h;contradiction

theorem earlier (xy : le o x y = true) (zx : less o z x = true) :
    less o z y = true := by
  rw [less,Bool.not_eq_true'] at zx ⊢
  cases test : le o y z with
  | false => rfl
  | true =>
    have bad : le o x z = true := o.trans xy test
    rw [bad] at zx; contradiction

def rank (o : Order) (x : Value) : List Value → Nat
  | [] => 0
  | z::zs => if less o z x then rank o x zs + 1 else rank o x zs

theorem monotone (xy : le o x y = true) (xs : List Value) : rank o x xs ≤ rank o y xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons z zs ih =>
    rw [rank,rank]
    cases smaller : less o z x with
    | true => rw [earlier xy smaller];exact Nat.succ_le_succ ih
    | false =>
      cases less o z y
      · exact ih
      · exact Nat.le.step ih

theorem strict (xy : less o x y = true) (mem : x ∈ xs) : rank o x xs < rank o y xs := by
  have before := le_of_less xy
  induction xs with
  | nil => cases mem
  | cons z zs ih =>
    rw [rank,rank]
    rcases List.mem_cons.mp mem with same|tail
    · subst z
      have self : le o x x = true := (total o x x).elim id id
      have no : less o x x = false := by rw [less,self]; rfl
      rw [no,xy]
      exact Nat.succ_le_succ (monotone before zs)
    · have lt := ih tail
      cases smaller : less o z x with
      | true => rw [earlier before smaller]; exact Nat.succ_lt_succ lt
      | false =>
        cases less o z y
        · exact lt
        · exact Nat.lt_succ_of_lt lt

theorem reflects (mem : y ∈ xs) :
    rank o x xs ≤ rank o y xs ↔ le o x y = true := by
  constructor
  · intro weak
    cases comparison : le o x y with
    | true => rfl
    | false =>
      have reversed : less o y x = true := by rw [less,comparison]; rfl
      exact False.elim (Nat.not_lt_of_le weak (strict reversed mem))
  · intro xy; exact monotone xy xs

def rating (o : Order) (xs : List Value) (x : Value) : SortKey :=
  .numeric (Int.ofNat (rank o x xs))

def key (o : Order) (xs : List Value) : Keyer := fun x => some (rating o xs x)

theorem embeds (mem : y ∈ xs) :
    ArraySort.le (rating o xs x) (rating o xs y) = true ↔ le o x y = true := by
  rw [rating,rating,ArraySort.le,decide_eq_true_eq]
  exact (show (rank o x xs : Int) ≤ (rank o y xs : Int) ↔ rank o x xs ≤ rank o y xs from Int.ofNat_le).trans (reflects mem)

end JsProof.Objects.Intl.CollatorSort
