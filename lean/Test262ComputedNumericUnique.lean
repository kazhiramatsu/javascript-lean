import Test262ComputedNumericInterval

/-!
The final digit is unique in the accepted spacing region. The proof quantifies over arbitrarily long and arbitrarily shifted base-ten alternatives, including all representations with the same minimal number of digits.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ComputedNumeric
open Values (Number Text)
open Values.Binary64 (units infinity distance)
open Decimal (Nearest point point_lt error scale)

variable {m k c u v j s p q : Nat}

theorem Digits.monotone (left : Digits k c) (right : Digits j c) : k ≤ j := by
  apply Nat.le_of_not_gt
  intro tooShort
  have small := Nat.pow_le_pow_right (by decide : 0 < 10) (Nat.le_sub_one_of_lt tooShort)
  exact Nat.not_lt_of_ge (Nat.le_trans small left.2.1) right.2.2

private theorem integral {a b : Nat} (width : c % 10 ≠ 0) (order : a ≤ b)
    (lb : (c-1)*10^a < s*10^b) (ub : s*10^b < (c+1)*10^a) :
    s = c ∧ b = a := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le order
  have shift : s*10^(a+d) = s*10^d*10^a := by
    rw [Nat.add_comm a d,Nat.pow_add,Nat.mul_assoc]
  rw [shift] at lb ub
  have lowerBound : c ≤ s * 10^d :=
    Nat.le_of_pred_lt (cancel_lt lb)
  have upperBound : s * 10^d ≤ c :=
    Nat.le_of_lt_succ (cancel_lt ub)
  have exactValue := Nat.le_antisymm lowerBound upperBound
  cases d with
  | zero =>
    rw [Nat.pow_zero,Nat.mul_one] at exactValue
    exact ⟨exactValue.symm,rfl⟩
  | succ d =>
    rw [exactValue,Nat.pow_succ,← Nat.mul_assoc,Nat.mul_mod_left] at width
    exact False.elim (width rfl)

theorem Spacing.unique (space : Spacing m k c u v)
    (other : Candidate m j s p q) (few : j ≤ k) :
    s = c ∧ p+v = u+q := by
  obtain ⟨positive,finite,width,lo,hi,finer⟩ := space
  obtain ⟨digits,nearest⟩ := other
  have den : 0 < 10^q := Nat.pow_pos (by decide)
  have first := below nearest den positive
  have last := above nearest den finite
  apply integral width _ (lower lo first) (upper last hi)
  apply Nat.le_of_not_gt
  intro smaller
  have bad := lower finer first
  have bound := Nat.lt_of_lt_of_le digits.2.2 (Nat.pow_le_pow_right (by decide : 0 < 10) few)
  have noMore : p+(v+1) ≤ u+q := by rw [← Nat.add_assoc]; exact smaller
  exact Nat.not_lt_of_ge
    (Nat.mul_le_mul (Nat.le_sub_one_of_lt bound)
      (Nat.pow_le_pow_right (by decide : 0 < 10) noMore)) bad

theorem Candidate.shortest (own : Candidate m k c u v) (space : Spacing m k c u v) :
    Shortest m k c u v := by
  refine ⟨own,?_⟩
  intro j s p q other
  rcases Nat.le_total k j with enough | small
  · exact enough
  obtain ⟨rfl,_⟩ := space.unique other small
  exact own.1.monotone other.1

theorem Shortest.all (own : Shortest m k c u v) (space : Spacing m k c u v)
    (other : Shortest m j s p q) :
    j = k ∧ s = c ∧ p+v = u+q := by
  have short := other.2 k c u v own.1
  exact ⟨Nat.le_antisymm short (own.2 j s p q other.1),space.unique other.1 short⟩

def fixed (s p q : Nat) : NumberText.Pair := ⟨s,1074+p-q⟩

theorem fixed_eq (coef : s = c) (same : p+v = u+q) : fixed s p q = fixed c u v := by
  have power : 1074+p-q = 1074+u-v := by
    rw [← Nat.add_sub_add_right (1074+p) v q,← Nat.add_sub_add_right (1074+u) q v,
      Nat.add_assoc 1074 p,same,← Nat.add_assoc,Nat.add_comm q v]
  rw [fixed,fixed,coef,power]

theorem Shortest.layout (own : Shortest m k c u v) (space : Spacing m k c u v)
    (other : Shortest m j s p q) :
    NumberText.layout (fixed s p q) = NumberText.layout (fixed c u v) := by
  obtain ⟨_,coefficient,exponent⟩ := own.all space other
  rw [fixed_eq coefficient exponent]

end JsProof.Test262.ComputedNumeric
