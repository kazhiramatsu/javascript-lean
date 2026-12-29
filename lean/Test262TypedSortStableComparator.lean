import ObjectTypedNatSchedule
import Test262TypedSortStableGrade

/-!
Evaluate each key, subtract exactly and inspect the Number sign. A
separate uniform bound proves there is no rounding error in this
subtraction, for each pair of allowed arguments.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSortStable
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays.NatSort (scalar sign)
open ArraySearch (toLength truncate)
set_option exponentiation.threshold 4096

def grade (i : Nat) : Int := .ofNat (bucket i)

def value (x y : Number) : Option Number := do
  let u ← term x
  let v ← term y
  let a := Int.ofNat (toLength (truncate u))
  let b := Int.ofNat (toLength (truncate v))
  guard (decide ((a-b).natAbs ≤ 2^53))
  return .ofInt (a-b)

def result (z : Number) : Int :=
  if z.lt (.ofInt 0) then -1 else if (Number.ofInt 0).lt z then 1 else 0

def cmp : V → V → Option Int
  | .primitive (.number x), .primitive (.number y) => (value x y).map result
  | _,_ => none

private theorem cast {i : Nat} (h : i < 128) : bucket i ≤ 2^52 :=
  Nat.le_trans (Nat.le_of_lt ((Nat.div_lt_iff_lt_mul (by decide : 0 < 4)).mpr
    (show i < 32 * 4 from h))) (by decide)

private theorem decode {i : Nat} (h : i < 128) :
    toLength (truncate (.ofNat (bucket i))) = bucket i :=
  ArraySearch.length_nat (Nat.le_trans (cast h) (by decide))

theorem difference {i j} (a : i < 128) (b : j < 128) :
    (grade i - grade j).natAbs ≤ 2^53 :=
  Nat.le_trans (Int.natAbs_sub_le _ _) (Nat.add_le_add (cast a) (cast b))

theorem arithmetic {i j} (a : i < 128) (b : j < 128) :
    term (.ofNat i) = some (.ofInt (grade i)) ∧
    term (.ofNat j) = some (.ofInt (grade j)) ∧
    value (.ofNat i) (.ofNat j) = some (.ofInt (grade i-grade j)) ∧
    (Number.ofInt (grade i-grade j)).finiteUnits =
      some (decide (grade i-grade j < 0),(grade i-grade j).natAbs * 2^1074) := by
  refine ⟨bucket_at a,bucket_at b,?_,Number.int_exact (difference a b)⟩
  rw [value,bucket_at a,bucket_at b]
  dsimp only [Bind.bind,Option.bind]
  rw [decode a,decode b]
  have limit : decide ((Int.ofNat (bucket i)-Int.ofNat (bucket j)).natAbs ≤ 2^53) = true :=
    decide_eq_true (difference a b)
  rw [limit];rfl

private theorem agreement {u v : Int} (ok : (u-v).natAbs ≤ 2^53) :
    result (.ofInt (u-v)) = sign u v := by
  rw [result,Number.int_lt ok (by decide),Number.int_lt (by decide) ok,sign]
  by_cases lt : u < v
  · rw [ite_eq_left (decide_eq_true (Int.sub_neg_of_lt lt)),ite_eq_left lt]
  · rw [ite_eq_right (fun h => lt (Int.lt_of_sub_neg (of_decide_eq_true h))),ite_eq_right lt]
    by_cases gt : v < u
    · rw [ite_eq_left (decide_eq_true (Int.sub_pos_of_lt gt)),ite_eq_left gt]
    · rw [ite_eq_right (fun h => gt (Int.lt_of_sub_pos (of_decide_eq_true h))),ite_eq_right gt]

theorem compared {i j} (a : i < 128) (b : j < 128) :
    cmp (scalar false i) (scalar false j) = some (sign (grade i) (grade j)) := by
  change (value (.ofNat i) (.ofNat j)).map result = _
  rw [(arithmetic a b).2.2.1,Option.map_some,agreement (difference a b)]

theorem ordered {xs : List Nat} (small : ∀ x ∈ xs, x < 128) :
    TypedArrays.NatSort.Sorted false grade xs (TypedArrays.NatSort.sort grade xs) cmp :=
  TypedArrays.NatSort.sorted
    (fun x hx => Nat.le_trans (Nat.le_of_lt (small x hx)) (by decide))
    (fun x hx y hy => compared (small x hx) (small y hy))
end JsProof.Test262.TypedSortStable
