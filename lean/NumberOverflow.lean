import NumberPrecision

/- The midpoint between the largest finite integer and the extra
   rounding point 2^1024 is itself rounded to infinity. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096

namespace JsProof.Values
namespace Binary64

def overflowThreshold : Nat := 2^1024 - 2^970

private def upper : Nat := 9007199254740992
private def lower : Nat := 9007199254740991
private def stride : Nat := 2^1023
private def middle : Nat := overflowThreshold * unit

private theorem midpoint :
    middle - lower*stride = upper*stride - middle := by decide

private theorem distance_low {x y : Nat} (h : x ≤ y) : distance x y = y-x := by
  rw [distance, Nat.sub_eq_zero_of_le h, Nat.zero_add]

private theorem distance_high {x y : Nat} (h : y ≤ x) : distance x y = x-y := by
  rw [distance, Nat.sub_eq_zero_of_le h, Nat.add_zero]

private theorem lower_closer {x : Nat} (h : x < middle) :
    distance x (lower*stride) < distance x (upper*stride) := by
  have u := Nat.lt_trans h (by decide : middle < upper*stride)
  rw [distance_low (Nat.le_of_lt u)]
  by_cases hLo : x ≤ lower*stride
  · rw [distance_low hLo]
    exact Nat.sub_lt_sub_right hLo (by decide)
  · have lo := Nat.le_of_not_ge hLo
    rw [distance_high lo]
    have left := Nat.sub_lt_sub_right lo h
    rw [midpoint] at left
    exact Nat.lt_trans left (Nat.sub_lt_sub_left u h)

private theorem upper_closer {x : Nat} (lo : middle ≤ x) (hi : x < upper*stride) :
    distance x (upper*stride) ≤ distance x (lower*stride) := by
  have l := Nat.le_trans (by decide : lower*stride ≤ middle) lo
  rw [distance_low (Nat.le_of_lt hi),distance_high l]
  have left := Nat.sub_le_sub_left lo (upper*stride)
  rw [← midpoint] at left
  exact Nat.le_trans left (Nat.sub_le_sub_right lo _)

private theorem last_round {x q : Nat} (lim : x < upper*stride)
    (bound : q ≤ upper) (nearest : NearestEven x stride q) :
    q < upper ↔ x < middle := by
  constructor
  · intro finite
    apply Nat.lt_of_not_ge
    intro overflow
    have closer := upper_closer overflow lim
    have le : q ≤ lower := Nat.le_of_lt_succ finite
    rcases Nat.eq_or_lt_of_le le with eq | lt
    · subst q
      rcases nearest upper with same|better|⟨_,even⟩
      · exact (by decide : lower ≠ upper) same
      · exact Nat.not_lt.mpr closer better
      · exact (by decide : lower % 2 ≠ 0) even
    · have v := Nat.mul_lt_mul_of_pos_right lt (by decide : 0 < stride)
      have l := Nat.le_trans (by decide : lower*stride ≤ middle) overflow
      have b := Nat.lt_of_lt_of_le v l
      have farther : distance x (lower*stride) < distance x (q*stride) := by
        rw [distance_high l,distance_high (Nat.le_of_lt b)]
        exact Nat.sub_lt_sub_left b v
      exact Nat.not_lt.mpr (nearest upper).le (Nat.lt_of_le_of_lt closer farther)
  · intro below
    refine Nat.lt_of_le_of_ne bound ?_
    intro eq
    subst q
    exact Nat.not_lt.mpr (nearest lower).le (lower_closer below)

theorem integer_finite (n : Nat) :
    integerMagnitude n < infinity ↔ n < overflowThreshold := by
  unfold integerMagnitude
  split
  next zero => subst n; exact iff_of_true (by decide) (by decide)
  next nz =>
    split
    next range =>
      by_cases small : n < 2^1023
      · have b : n.log2 ≤ 1022 := Nat.le_of_lt_succ ((Nat.log2_lt nz).mpr small)
        have bound := Nat.add_le_add (Nat.mul_le_mul_right unit (Nat.add_le_add_right b 1022))
          (significand_bounds nz).2
        exact iff_of_true (Nat.lt_of_le_of_lt bound (by decide))
          (Nat.lt_trans small (by decide))
      · have e : n.log2 = 1023 := (Nat.log2_eq_iff nz).mpr ⟨Nat.le_of_not_gt small,range⟩
        have round := significand_nearest n
        rw [e] at round
        have cap : n*unit < upper*stride :=
          Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right range (by decide : 0 < unit)) (by decide)
        have result := last_round cap (significand_bounds nz).2 round
        rw [e,payload,show infinity = (1023+1022)*unit+upper by decide]
        constructor
        · intro lt
          have left := result.mp (Nat.lt_of_add_lt_add_left lt)
          exact Nat.lt_of_not_ge fun ge => Nat.not_lt.mpr (Nat.mul_le_mul_right unit ge) left
        · intro lt
          exact Nat.add_lt_add_left
            (result.mpr (Nat.mul_lt_mul_of_pos_right lt (by decide : 0 < unit))) _
    next huge =>
      exact iff_of_false (Nat.lt_irrefl _)
        (fun small => huge (Nat.lt_trans small (by decide)))

end Binary64

namespace Number
open Binary64

theorem finite_natural (n : Nat) :
    (ofNat n).isFinite = true ↔ n < overflowThreshold := by
  rw [ofNat,fromMagnitude,dite_eq_left (integer_bound n),isFinite,
    decide_eq_true_eq,integer_finite]

theorem overflow (n : Nat) : ofNat n = posInfinity ↔ overflowThreshold ≤ n := by
  constructor
  · intro eq
    exact Nat.le_of_not_gt fun lt =>
      (by decide : posInfinity.isFinite ≠ true) (eq ▸ (finite_natural n).mpr lt)
  · intro hi
    have eq := Nat.le_antisymm (integer_bound n)
      (Nat.le_of_not_gt fun lt => Nat.not_lt.mpr hi ((integer_finite n).mp lt))
    rw [ofNat,eq]
    rfl

theorem negative_overflow (n : Nat) :
    ofInt (.negSucc n) = negInfinity ↔ overflowThreshold ≤ n+1 := by
  rw [ofInt_negSucc,← overflow]
  exact ⟨fun h => (negate_negate _).symm.trans (congrArg negate h),
    fun h => congrArg negate h⟩

end Number
end JsProof.Values
