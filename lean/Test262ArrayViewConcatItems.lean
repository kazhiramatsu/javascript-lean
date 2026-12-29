import ObjectArrayLiteralIterator
import ObjectCountedLoop
import Test262KeyedTableSyntax

/-!
The local items array starts with holes. Each assignment fills the
next index before its value is stored in the typed receiver. The default
values iterator consumes that completed dense array in ascending order.
The completion scan obtains the same list for either iterator edition.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayViewConcat
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open CountedLoop (value)
open ArrayJoin (item)
open Arrays (maxLength)
open Iteration.Indexed (Layout Collected plain start)

def prior (xs : Nat → Nat) (assigned i : Nat) :=
  if i < assigned then some (value (xs i)) else none

theorem inserted (xs : Nat → Nat) (i j : Nat) :
    prior xs (i+1) j = if j = i then some (value (xs i)) else prior xs i j := by
  rw [prior,prior]
  rcases Nat.lt_trichotomy j i with lt|eq|gt
  · rw [ite_eq_left (Nat.lt_succ_of_lt lt),ite_eq_right (Nat.ne_of_lt lt),ite_eq_left lt]
  · subst j;rw [ite_eq_left (Nat.lt_succ_self _),ite_eq_left rfl]
  · rw [ite_eq_right (Nat.not_lt.mpr gt),ite_eq_right (Nat.ne_of_gt gt),
      ite_eq_right (Nat.not_lt.mpr (Nat.le_of_lt gt))]

def elements (xs : Nat → Nat) (i : Nat) : Nat → List V
  | 0 => []
  | n+1 => value (xs i) :: elements xs (i+1) n

theorem size (xs : Nat → Nat) (i n : Nat) : (elements xs i n).length = n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => rw [elements,List.length_cons,ih]

theorem present (xs : Nat → Nat) (i n j : Nat) (lt : j < n) :
    item (elements xs i n) j = some (value (xs (i+j))) := by
  induction n generalizing i j with
  | zero => cases lt
  | succ n ih =>
    cases j with
    | zero => rfl
    | succ j =>
      rw [elements,item,Nat.add_succ i j,← Nat.succ_add i j]
      exact ih _ _ (Nat.lt_of_succ_lt_succ lt)

def buffer (vs : List V) : Heap Unit := ⟨[ArrayJoin.Dense.array id vs],()⟩

structure Items (xs : Nat → Nat) (n : Nat) : Prop where
  length : (elements xs 0 n).length = n
  stored : ∀ j, j < n → item (elements xs 0 n) j = prior xs n j
  iterator : ∀ p : Layout, ∃ u, Collected (plain p)
    (start (buffer (elements xs 0 n)) 0 .value) (elements xs 0 n) u ∧
    u.heap.node 0 = some (ArrayJoin.Dense.array id (elements xs 0 n)) ∧
    u.cursor.source = none

theorem collected (xs : Nat → Nat) {n : Nat} (small : n ≤ maxLength) : Items xs n := by
  refine ⟨size ..,?_,?_⟩
  · intro j lt
    rw [present xs 0 n j lt,Nat.zero_add,prior,ite_eq_left lt]
  · intro layout
    exact Iteration.Indexed.Literal.dense layout rfl (by rw [size]; exact small)
end JsProof.Test262.ArrayViewConcat
