import Test262NumberTextInterval

/-!
For an exact positive integer, certify the two nearby grid values round away from the integer. Any shortest positional spelling in the supported radices has at most 21 binary digits in its significand, so a distinct rational cannot fit inside the two guards. The denominator can be arbitrarily large.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlPluralText
open Values


open Values.Binary64 Decimal
def cap : Nat := 2^21
def rankOf (x d : Nat) := rank (x * scale) d

variable {x n a b c d : Nat}

theorem same_scale (dp : 0 < d) (bp : 0 < b) (equal : c * b = a * d) :
    rankOf c d = rankOf a b :=
  ((nearest_iff _ bp _).mp ((rank_nearest (c * scale) dp).equivalent dp bp equal)).symm

theorem ordered (dp : 0 < d) (bp : 0 < b) (bound : c * b ≤ a * d) :
    rankOf c d ≤ rankOf a b := by
  have p := Nat.mul_pos dp bp
  rw [same_scale (c:=c) (a:=c*b) dp p (by rw [Nat.mul_assoc, Nat.mul_comm b]),
      same_scale (c:=a) (a:=a*d) bp p (by rw [Nat.mul_assoc])]
  exact NumberText.rank_monotone p (Nat.mul_le_mul_right _ bound)

structure Isolated (n : Nat) : Prop where
  valid : 0 < n
  below : rankOf (n*cap-1) cap < rankOf n 1
  above : rankOf n 1 < rankOf (n*cap+1) cap

theorem outside (h : Isolated n) (pos : 0 < d) (limit : d = 1 ∨ x < cap)
    (low : x < n * d) : rankOf x d < rankOf n 1 := by
  refine Nat.lt_of_le_of_lt (ordered pos (by decide : 0 < cap) ?_) h.below
  rcases Nat.le_total d cap with small|large
  · have first := Nat.mul_le_mul_right cap (show x+1 ≤ n*d from low)
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_right_comm n d cap] at first
    have enough := Nat.le_trans (Nat.add_le_add_left small (x*cap)) first
    rw [Nat.sub_mul,Nat.one_mul]
    exact Nat.le_sub_of_add_le enough
  · have lt := limit.resolve_left (fun eq => Nat.not_le_of_lt (by decide : 1 < cap)
      (eq ▸ large))
    have full : cap ≤ n*cap := by
      have ge : 1 ≤ n := h.valid
      exact Nat.le_trans (Nat.le_of_eq (Nat.one_mul cap).symm) (Nat.mul_le_mul_right cap ge)
    exact Nat.mul_le_mul (Nat.le_sub_of_add_le (Nat.le_trans lt full)) large

theorem isolated (h : Isolated n) (pos : 0 < d) (limit : d = 1 ∨ x < cap)
    (read : rankOf x d = rankOf n 1) : x = n * d := by
  have lb := Nat.le_of_not_gt (fun small => Nat.ne_of_lt (outside h pos limit small) read)
  apply Nat.le_antisymm _ lb
  apply Nat.le_of_not_gt
  intro more
  have bound : d ≤ cap := by
    rcases limit with rfl|small
    · decide
    · have full : d ≤ n*d := Nat.le_trans (Nat.le_of_eq (Nat.one_mul d).symm) (Nat.mul_le_mul_right d h.valid)
      exact Nat.le_trans full (Nat.le_trans (Nat.le_of_lt more) (Nat.le_of_lt small))
  have high : (n*cap+1)*d ≤ x*cap := by
    have target := Nat.mul_le_mul_right cap (show n*d+1 ≤ x from more)
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_right_comm n d cap] at target
    rw [Nat.add_mul,Nat.one_mul]
    exact Nat.le_trans (Nat.add_le_add_left bound _) target
  exact Nat.ne_of_lt (Nat.lt_of_lt_of_le h.above (ordered (by decide) pos high)) read.symm

def guardBand (n : Nat) := if n = 0 then true else
  decide (rankOf (n*cap-1) cap < rankOf n 1 ∧ rankOf n 1 < rankOf (n*cap+1) cap)

theorem guarded (ok : guardBand n = true) (pos : 0 < n) : Isolated n := by
  rw [guardBand,ite_eq_right (Nat.ne_of_gt pos),decide_eq_true_eq] at ok
  exact ⟨pos,ok.1,ok.2⟩

end JsProof.Test262.IntlPluralText
