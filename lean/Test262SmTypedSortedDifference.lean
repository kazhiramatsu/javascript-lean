import Test262SmTypedStableSort
import Test262SmTypedSortedDigit
import Test262TypedSortStableComparator

/-!
Restrict the subtraction callback to exact integer arguments. Each sign equals that of mathematical ordering for the entire input product. The chosen sorting schedule and every permitted alternative share the same answer.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedSorted
open Objects
open Values (Number Datum)
open GeneratorMeta (flag key num V unpack repack guarded)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take)
open TypedArrayStates (target targetId)
open TypedArrays (Element Witness)
open TypedColumn (Built Writes Normalized)
open ByteConversions (Column atIndex)
open DataViews (Encoding Update Admits History)
open TypedArrayIndex (Snapshot Valid Classified)
open TypedArrayWrite (fromHeap fromView ElementWrite)
open SmTypedSet (config live bytesOf)
open SmTypedSeries


open TypedSortStable (result)
open TypedArrays.NatSort (scalar sign Sorted)
open ArraySearch (toLength truncate)

def grade (x : Nat) := Int.ofNat x

def diff (x y : Number) : Option Number := do
  let u := grade (toLength (truncate x))
  let v := grade (toLength (truncate y))
  guard (decide ((u-v).natAbs ≤ 2^53))
  return .ofInt (u-v)

def cmp : Callback
  | .primitive (.number x), .primitive (.number y) => (diff x y).map result
  | _,_ => none

theorem bounded {i j : Nat} (lo : i < 256) (hi : j < 256) :
    (grade i-grade j).natAbs ≤ 2^53 :=
  Nat.le_trans (Int.natAbs_sub_le _ _) (Nat.le_trans
    (Nat.add_le_add (Nat.le_of_lt lo) (Nat.le_of_lt hi)) (by decide : 256+256 ≤ 2^53))

theorem sign_of_difference {u v : Int} (small : (u-v).natAbs ≤ 2^53) :
    result (.ofInt (u-v)) = sign u v := by
  rw [result,Number.int_lt small (by decide),Number.int_lt (by decide) small,sign]
  by_cases lt : u < v
  · rw [ite_eq_left (decide_eq_true (Int.sub_neg_of_lt lt)),ite_eq_left lt]
  · rw [ite_eq_right (fun h => lt (Int.lt_of_sub_neg (of_decide_eq_true h))),ite_eq_right lt]
    by_cases gt : v < u
    · rw [ite_eq_left (decide_eq_true (Int.sub_pos_of_lt gt)),ite_eq_left gt]
    · rw [ite_eq_right (fun h => gt (Int.lt_of_sub_pos (of_decide_eq_true h))),ite_eq_right gt]

theorem difference {i j : Nat} (lo : i < 256) (hi : j < 256) :
    diff (.ofNat i) (.ofNat j) = some (.ofInt (grade i-grade j)) ∧
    (Number.ofInt (grade i-grade j)).finiteUnits =
      some (decide (grade i-grade j < 0),(grade i-grade j).natAbs * 2^1074) := by
  refine ⟨?_,Number.int_exact (bounded lo hi)⟩
  rw [diff,ArraySearch.length_nat (Nat.le_trans (Nat.le_of_lt lo) (by decide)),
    ArraySearch.length_nat (Nat.le_trans (Nat.le_of_lt hi) (by decide))]
  dsimp only
  rw [decide_eq_true (bounded lo hi)]
  rfl

theorem agreement {i j : Nat} (lo : i < 256) (hi : j < 256) :
    cmp (scalar false i) (scalar false j) = some (sign (grade i) (grade j)) := by
  change (diff (.ofNat i) (.ofNat j)).map result = _
  rw [(difference lo hi).1,Option.map_some,sign_of_difference (bounded lo hi)]

theorem complete {xs} (small : Small xs) :
    Sorted false grade xs (TypedArrays.NatSort.sort grade xs) cmp :=
  TypedArrays.NatSort.sorted
    (fun x hx => Nat.le_trans (Nat.le_of_lt (small x hx)) (by decide))
    (fun x hx y hy => agreement (small x hx) (small y hy))

end JsProof.Test262.SmTypedSorted
