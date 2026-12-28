import Test262Decimal
import Test262NumberText

/-!
Uniqueness criterion for the shortest nonnegative decimal in ECMA-262 16th edition §6.1.6.1.20 step 5. A spelling that merely rounds to the right bits need not be shortest or unique.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ComputedNumeric
open Values (Number Text)
open Values.Binary64 (units infinity distance)
open Decimal (Nearest point point_lt error scale)

/-- The alternative numeral is s × 10^(p-q). Both powers are unbounded.
    In the specification notation n = k + p - q. -/
def Digits (k s : Nat) : Prop := 1 ≤ k ∧ 10^(k-1) ≤ s ∧ s < 10^k

def Candidate (m k s p q : Nat) : Prop :=
  Digits k s ∧ Nearest (s * 10^p * scale) (10^q) m

def Shortest (m k s p q : Nat) : Prop :=
  Candidate m k s p q ∧ ∀ j a b d, Candidate m j a b d → k ≤ j

/-- One-sided spacing certificates suffice. The outer limits separate
    consecutive coefficients on the chosen grid. The last inequality
    also separates every finer grid with at most k digits. -/
def Spacing (m k c u v : Nat) : Prop :=
  0 < m ∧ m < infinity ∧ c % 10 ≠ 0 ∧
  (c-1) * 10^u * scale ≤ point (10^v) (m-1) ∧
  point (10^v) (m+1) ≤ (c+1) * 10^u * scale ∧
  (10^k-1) * 10^u * scale ≤ point (10^(v+1)) (m-1)

instance (m k c u v : Nat) : Decidable (Spacing m k c u v) := by
  unfold Spacing
  infer_instance

instance (k s : Nat) : Decidable (Digits k s) := by
  unfold Digits
  infer_instance

theorem below {t d m : Nat} (nearest : Nearest t d m)
    (positive : 0 < d) (pos : 0 < m) : point d (m-1) < t := by
  have smaller := Nat.sub_one_lt (Nat.ne_of_gt pos)
  have adjacent := point_lt positive smaller
  have chosen := (nearest.2 (m-1) (Nat.le_trans (Nat.le_of_lt smaller) nearest.1)).le
  apply Nat.lt_of_not_ge
  intro bad
  have also := Nat.le_trans bad (Nat.le_of_lt adjacent)
  rw [error,error,distance,distance,Nat.sub_eq_zero_of_le bad,
    Nat.sub_eq_zero_of_le also,Nat.zero_add,Nat.zero_add] at chosen
  exact Nat.not_lt_of_ge chosen (Nat.sub_lt_sub_right bad adjacent)

theorem above {t d m : Nat} (nearest : Nearest t d m)
    (positive : 0 < d) (finite : m < infinity) : t < point d (m+1) := by
  have adjacent := point_lt positive (Nat.lt_succ_self m)
  have chosen := (nearest.2 (m+1) finite).le
  apply Nat.lt_of_not_ge
  intro bad
  have also := Nat.le_trans (Nat.le_of_lt adjacent) bad
  rw [error,error,distance,distance,Nat.sub_eq_zero_of_le bad,
    Nat.sub_eq_zero_of_le also,Nat.add_zero,Nat.add_zero] at chosen
  exact Nat.not_lt_of_ge chosen (Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le adjacent bad) adjacent)

theorem cancel_lt {x y n : Nat} (less : x*n < y*n) : x < y :=
  Nat.lt_of_not_ge (fun opp => Nat.not_lt_of_ge (Nat.mul_le_mul_right n opp) less)

private theorem clear_denominators {a b p q r s : Nat}
    (ineq : a * 10^p * scale * 10^q < b * 10^r * scale * 10^s) :
    a * 10^(p+q) < b * 10^(r+s) := by
  rw [Nat.mul_right_comm (a*10^p),Nat.mul_right_comm (b*10^r)] at ineq
  rw [Nat.pow_add,Nat.pow_add,← Nat.mul_assoc,← Nat.mul_assoc]
  exact cancel_lt ineq

theorem lower {a b i u v p q : Nat}
    (left : a * 10^u * scale ≤ point (10^v) i)
    (right : point (10^q) i < b * 10^p * scale) :
    a * 10^(u+q) < b * 10^(p+v) := by
  have le := Nat.mul_le_mul_right (10^q) left
  have lt := Nat.mul_lt_mul_of_pos_right right (Nat.pow_pos (by decide : 0 < 10) (n := v))
  rw [point,Nat.mul_right_comm (units i)] at le
  exact clear_denominators (Nat.lt_of_le_of_lt le lt)

theorem upper {a b i u v p q : Nat}
    (left : a * 10^p * scale < point (10^q) i)
    (right : point (10^v) i ≤ b * 10^u * scale) :
    a * 10^(p+v) < b * 10^(u+q) := by
  have lt := Nat.mul_lt_mul_of_pos_right left (Nat.pow_pos (by decide : 0 < 10) (n := v))
  have le := Nat.mul_le_mul_right (10^q) right
  rw [point,Nat.mul_right_comm (units i)] at le
  exact clear_denominators (Nat.lt_of_lt_of_le lt le)

end JsProof.Test262.ComputedNumeric
