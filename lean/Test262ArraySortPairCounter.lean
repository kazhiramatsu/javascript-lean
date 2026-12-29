import Test262ArraySortPairRealm
import NumberOrder

/-!
Postfix ++ on a nonnegative exact integer. Keep the stored counter
as a natural up to 2^53. At the boundary the mathematical successor
rounds to the lower even binary64 value, so the counter remains there
however many further conversions are requested.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArraySortPair
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text Reader)
open IteratorCells (State Memory plain literal)
open IteratorCells.Id (source arrayProto root control mapFn global)
open ArrayThis.Read (eq3 returned)
open ArrayThis (checkedField checked_get methodId variableSlot)
open Assign (lengthKey indexKey)
open Assignments (ascii)
open ArraySort.Abort (Allowed)
open TypedArrays.Order (Query)
open TypedArrays.Order.Abort (issue)
open ArraySort (Keyer SortKey)
open ArraySortHooks (Reads)
set_option exponentiation.threshold 4096

def bump (n : Nat) := if n < 2^53 then n+1 else n

structure Bumped (n m : Nat) : Prop where
  before : (Number.ofNat n).finiteUnits = some (false,n*2^1074)
  after : (Number.ofNat m).finiteUnits = some (false,m*2^1074)
  operand : (Number.ofNat 1).finiteUnits = some (false,1*2^1074)
  result : Number.ofNat (n+1) = Number.ofNat m
  bound : m ≤ 2^53

theorem next_safe {n : Nat} (safe : n ≤ 2^53) : bump n ≤ 2^53 := by
  rw [bump];split
  · assumption
  · exact safe

theorem bumped {n : Nat} (safe : n ≤ 2^53) : Bumped n (bump n) := by
  refine ⟨Number.natural_exact safe,Number.natural_exact (next_safe safe),
    Number.natural_exact (by decide),?_,next_safe safe⟩
  by_cases small : n < 2^53
  · rw [bump,ite_eq_left small]
  · have eq := Nat.le_antisymm safe (Nat.ge_of_not_lt small)
    subst n
    rfl

theorem advances (n : Nat) : n ≤ bump n := by
  unfold bump
  split
  · exact Nat.le_succ _
  · exact Nat.le_refl _

def count : Nat → Nat → Nat
  | n,0 => n
  | n,k+1 => count (bump (bump n)) k

theorem count_safe {n : Nat} (safe : n ≤ 2^53) (k : Nat) : count n k ≤ 2^53 := by
  induction k generalizing n with
  | zero => exact safe
  | succ k ih => exact ih (next_safe (next_safe safe))

theorem count_mono (n k : Nat) : n ≤ count n k := by
  induction k generalizing n with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    exact Nat.le_trans (advances n) (Nat.le_trans (advances _) (ih _))

theorem threshold {b k : Nat} (small : b ≤ 2) (nonempty : 0 < k) :
    (Number.ofNat (count 0 k)).lt (.ofNat b) = false := by
  cases k with
  | zero => cases nonempty
  | succ k =>
    rw [Number.natural_lt (count_safe (by decide) _) (Nat.le_trans small (by decide))]
    exact decide_eq_false (Nat.not_lt_of_le (Nat.le_trans small (count_mono 2 k)))

theorem fails_empty :
    (Number.ofNat (count 0 0)).lt (.ofNat 2) = true := rfl

end JsProof.Test262.ArraySortPair
