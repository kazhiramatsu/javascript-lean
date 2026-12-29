import Test262MathRoundExact
import NumberPrecision

/-!
Both monotone Number counters. Integer comparisons, strict equality at the exceptional input, and updates are justified before using an unbounded natural as the iteration count.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.MathRound
open JsProof.Values
open Compound.ArithmeticNumber (sum quotient)
open MathIntegral (eval Rounded)
open MathDual (Small tenth)

def index (descending : Bool) (n : Nat) : Int := if descending then -(n:Int) else n

def delta (descending : Bool) : Int := if descending then -1 else 1

theorem abs_index (s : Bool) (n : Nat) : (index s n).natAbs = n := by
  cases s
  · rfl
  · exact Int.natAbs_neg _

theorem small (s : Bool) (bound : n ≤ 1001) : Small (index s n) := by
  unfold Small
  rw [abs_index]
  exact Nat.le_trans bound (by decide)

theorem advance (s : Bool) (n : Nat) : index s (n+1) = index s n + delta s := by
  cases s
  · rfl
  · change -((n+1:Nat):Int) = -(n:Int) + (-1)
    rw [Int.natCast_succ,Int.neg_add]

theorem added (s : Bool) (bound : n ≤ 1000) :
    sum (.ofInt (index s n)) (.ofInt (delta s)) = some (.ofInt (index s (n+1))) := by
  have endOk := small s (Nat.succ_le_succ bound)
  rw [advance] at endOk ⊢
  exact MathDual.exact_add (small s (Nat.le_succ_of_le bound)) (by cases s <;> decide) endOk

def test (s : Bool) (n m : Nat) :=
  if s then (Number.ofInt (index s n)).ge (.ofInt (index s m))
  else (Number.ofInt (index s n)).le (.ofInt (index s m))

theorem test_iff (s : Bool) (inRange : n ≤ 1001) (limit : m ≤ 1001) :
    test s n m = true ↔ n ≤ m := by
  cases s
  · change (Number.ofInt (index false n)).le (.ofInt (index false m)) = true ↔ _
    rw [Number.int_le (small false inRange) (small false limit),decide_eq_true_eq]
    exact Int.ofNat_le
  · change (Number.ofInt (index true n)).ge (.ofInt (index true m)) = true ↔ _
    rw [Number.int_ge (small true inRange) (small true limit),decide_eq_true_eq]
    exact Int.neg_le_neg_iff.trans Int.ofNat_le

def selected (s : Bool) (n : Nat) :=
  s && (Number.ofInt (index s n)).strictEqual (.ofInt (-5))

theorem selected_iff (s : Bool) (bound : n ≤ 1000) :
    selected s n = true ↔ s = true ∧ n = 5 := by
  rw [selected,Bool.and_eq_true,Number.strict_int_iff (small s (Nat.le_succ_of_le bound))
    (by decide)]
  constructor
  · rintro ⟨rfl,eq⟩
    exact ⟨rfl,(abs_index true n).symm.trans (congrArg Int.natAbs eq)⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨rfl,rfl⟩

end JsProof.Test262.MathRound
