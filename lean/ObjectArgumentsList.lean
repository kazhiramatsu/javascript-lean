import ObjectArguments
import ObjectRules
import ObjectArraySearchWindow

/-!
ECMA-262 (2025) §§7.3.19, 20.2.3.1. CreateListFromArrayLike on
the initial arguments object of a strict function. Reads use ascending
indices with no HasProperty probes. Every index is an own data property
and reading any of them preserves the state for the next operation.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.Arguments.Apply
open Values

open Assign

variable {S : Type}

inductive Items (call : Calls S) (h : Heap S) (i : ObjectId) :
    Nat → Nat → List Value → Prop where
  | done : Items call h i k 0 []
  | next : Get call h i (indexKey k) (.object i) 1 (.normal v,h) →
      Items call h i (k+1) n rest → Items call h i k (n+1) (v::rest)

def Listed (call : Calls S) (h : Heap S) (i : ObjectId) (xs : List Value) :=
  ∃ x : Number, Get call h i lengthKey (.object i) 1 (.normal (.primitive (.number x)),h) ∧
    Items call h i 0 (ArraySearch.toLength (ArraySearch.truncate x)) xs

variable {h : Heap S} {proto i k : Nat} {xs ys : List Value}

theorem tail (node : h.node i = some (visible proto xs))
    (bound : xs.length ≤ Arrays.maxLength) (room : k + ys.length ≤ xs.length)
    (suffix : ∀ j, atIndex xs (k+j) = atIndex ys j) (call : Calls S) :
    Items call h i k ys.length ys := by
  induction ys generalizing k with
  | nil => exact .done
  | cons y rest ih =>
    have small : k < Arrays.maxLength := by
      have enough := Nat.le_trans room bound
      exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos _)) enough
    have own := initial_index proto xs k bound small
    have base : atIndex xs k = some y := suffix 0
    rw [base] at own
    apply Items.next ⟨_,.own node own,.data⟩
    apply ih
    · rw [Nat.succ_add]
      exact room
    · intro j
      rw [Nat.succ_add]
      exact suffix (j+1)

theorem visible_list (node : h.node i = some (visible proto xs))
    (bound : xs.length ≤ Arrays.maxLength) (call : Calls S) : Listed call h i xs := by
  refine ⟨.ofNat xs.length,⟨_,.own node (initial_length ..),.data⟩,?_⟩
  rw [ArraySearch.length_nat (Nat.le_trans bound (by decide))]
  apply tail node bound
  · rw [Nat.zero_add];exact Nat.le_refl _
  · intro j;rw [Nat.zero_add]

theorem deterministic {n m : Nat} {call : Calls S}
    (a : Items call h i k n xs) (b : Items call h i k m ys) (same : n = m) : xs = ys := by
  induction a generalizing ys m with
  | done => cases same;cases b;rfl
  | next first _ ih =>
    cases same
    cases b with
    | next second later =>
      have eq := (get_iff.mp first).symm.trans (get_iff.mp second)
      cases eq
      exact congrArg _ (ih later rfl)

theorem unique {call : Calls S} (a : Listed call h i xs) (b : Listed call h i ys) : xs = ys := by
  obtain ⟨x,first,u⟩ := a
  obtain ⟨y,second,v⟩ := b
  have eq := (get_iff.mp first).symm.trans (get_iff.mp second)
  cases eq
  exact deterministic u v rfl

end JsProof.Objects.Arguments.Apply
