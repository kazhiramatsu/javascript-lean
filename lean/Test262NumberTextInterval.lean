import Test262NumberTextGrid

/-! Round-to-nearest is monotone. Its preimage at a given magnitude is
an interval, including the proper endpoints for even significands.
This reduces each decimal grid to the two neighbors of the exact value. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096

namespace JsProof.Test262.NumberText
open Values

open Values.Binary64 Decimal

variable {x y a b m d c j p : Nat}

theorem fallback_order (pos : 0 < x) (bound : x < 10^(p+1)) :
    atOrder x (fallback x p) := by
  induction p with
  | zero => exact ⟨pos,bound⟩
  | succ p ih =>
    rw [fallback]
    split
    next lo => exact ⟨lo,bound⟩
    next hi => exact ih (Nat.lt_of_not_ge hi)

theorem order_valid (pos : 0 < x) : atOrder x (order x) := by
  rw [order]
  dsimp only
  split
  next h => exact h
  split
  next h => exact h
  exact fallback_order pos (Nat.lt_of_lt_of_le Nat.lt_log2_self
    (Nat.pow_le_pow_left (by decide : 2 ≤ 10) _))

theorem exact_positive (pos : 0 < m) : 0 < exactValue m := by
  have start : point factor 0 = 0 := by
    rw [point,subnormal_interval (Nat.zero_le _),Nat.zero_mul]
  have up := point_lt factor_positive pos
  rw [start] at up
  exact up

theorem dist_left (h : a ≤ x) : distance x a = x-a := by
  rw [distance,Nat.sub_eq_zero_of_le h,Nat.add_zero]

theorem dist_right (h : x ≤ a) : distance x a = a-x := by
  rw [distance,Nat.sub_eq_zero_of_le h,Nat.zero_add]

theorem move_right (lower : x < y) (order : b < a) (dist : distance x a ≤ distance x b) :
    distance y a < distance y b := by
  rcases Nat.le_total a y with left|right
  · rw [dist_left left,dist_left (Nat.le_trans (Nat.le_of_lt order) left)]
    exact Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le order left) order
  · have xa := Nat.lt_of_lt_of_le lower right
    have bx : b < x := Nat.lt_of_not_ge fun h => by
      rw [dist_right (Nat.le_of_lt xa),dist_right h] at dist
      exact Nat.not_lt_of_le dist (Nat.sub_lt_sub_right h order)
    rw [dist_right right,dist_left (Nat.le_of_lt (Nat.lt_trans bx lower))]
    rw [dist_right (Nat.le_of_lt xa),dist_left (Nat.le_of_lt bx)] at dist
    exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.sub_le_sub_left (Nat.le_of_lt lower) a) dist)
      (Nat.sub_lt_sub_right (Nat.le_of_lt bx) lower)

theorem rank_monotone (pos : 0 < d) (h : x ≤ y) : rank x d ≤ rank y d := by
  rcases Nat.eq_or_lt_of_le h with eq|lt
  · rw [eq]; exact Nat.le_refl _
  have l := rank_nearest x pos
  have r := rank_nearest y pos
  apply Nat.le_of_not_gt
  intro gt
  have left := (l.2 _ r.1).le
  have right := (r.2 _ l.1).le
  exact Nat.not_lt_of_le right (move_right lt (point_lt pos gt) left)

theorem fits_iff : fits m d c = true ↔ Accepts m d c := by
  rw [fits,decide_eq_true_eq]
  exact (nearest_iff _ factor_positive m).symm

theorem inward_left (h : Accepts m d c) (lo : c*d ≤ j*d) (hi : j*d ≤ exactValue m) :
    Accepts m d j := by
  have first := (nearest_iff _ factor_positive _).mp h
  have last : rank (exactValue m) factor = m := rank_exact factor_positive h.1
  apply (nearest_iff _ factor_positive _).mpr
  exact Nat.le_antisymm (Nat.le_trans (rank_monotone factor_positive hi) (Nat.le_of_eq last))
    (Nat.le_trans (Nat.le_of_eq first.symm) (rank_monotone factor_positive lo))

theorem inward_right (h : Accepts m d c) (lo : exactValue m ≤ j*d) (hi : j*d ≤ c*d) :
    Accepts m d j := by
  have first := (nearest_iff _ factor_positive _).mp h
  have last : rank (exactValue m) factor = m := rank_exact factor_positive h.1
  apply (nearest_iff _ factor_positive _).mpr
  exact Nat.le_antisymm (Nat.le_trans (rank_monotone factor_positive hi) (Nat.le_of_eq first))
    (Nat.le_trans (Nat.le_of_eq last.symm) (rank_monotone factor_positive lo))

theorem from_below (h : Accepts m d c) (le : c ≤ exactValue m / d) :
    Accepts m d (exactValue m / d) :=
  inward_left h (Nat.mul_le_mul_right d le) (Nat.div_mul_le_self _ _)

theorem upper (x : Nat) (pos : 0 < d) : x < (x/d+1)*d := by
  rw [Nat.mul_comm]
  exact Nat.lt_mul_div_succ x pos

theorem from_above (h : Accepts m d c) (pos : 0 < d) (gt : exactValue m / d < c) :
    Accepts m d (exactValue m / d + 1) :=
  inward_right h (Nat.le_of_lt (upper _ pos)) (Nat.mul_le_mul_right d gt)

end JsProof.Test262.NumberText
