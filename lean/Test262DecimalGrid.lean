import NumberOrder

/- ECMA-262, 16th edition, §6.1.6.1.
   Order the nonnegative binary64 values by raw magnitude. Include the
   specified virtual rounding point 2^1024 at the infinity encoding.
   Units are multiples of the smallest positive subnormal, 2^(-1074). -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096

namespace JsProof.Test262.Decimal
open Values Values.Binary64

def scale : Nat := 2^1074

theorem scale_pos : 0 < scale := Nat.pow_pos (by decide)

theorem virtual_endpoint : units infinity = (2^1024) * scale := by decide +kernel

-- Below the virtual endpoint this is the significand with its implicit
-- bit restored. The virtual endpoint uses an even significand as well.
def significandAt (m : Nat) : Nat :=
  if m = infinity then 2^53
  else if m / unit = 0 then m % unit
  else unit + m % unit

theorem significand_parity (m : Nat) : significandAt m % 2 = m % 2 := by
  have factor : 2 ∣ unit := ⟨2^51, by decide⟩
  have even : unit % 2 = 0 := Nat.mod_eq_zero_of_dvd factor
  rw [significandAt]
  split
  next h => rw [h]; decide
  · split
    · exact Nat.mod_mod_of_dvd m factor
    · rw [Nat.add_mod,even,Nat.zero_add,Nat.mod_mod,Nat.mod_mod_of_dvd _ factor]

private theorem normal_units (k f : Nat) (h : f < unit) :
    units ((k+1) * unit + f) = (unit+f) * 2^k := by
  have parts : ((k+1)*unit+f)/unit = k+1 ∧ ((k+1)*unit+f)%unit = f :=
    (Nat.div_mod_unique (by decide : 0 < unit)).mpr
      ⟨by rw [Nat.mul_comm unit,Nat.add_comm f],h⟩
  rw [units]
  dsimp only
  rw [parts.1,parts.2,ite_eq_right (Nat.succ_ne_zero k)]
  rfl

-- This also covers an exact carry to the next exponent. The lower
-- endpoint is shared with the preceding interval.
theorem normal_interval {m : Nat} (k : Nat) (lo : unit ≤ m) (hi : m ≤ unit+unit) :
    units (k * unit + m) = m * 2^k := by
  rcases Nat.eq_or_lt_of_le hi with rfl | small
  · have carry : k*unit+(unit+unit) = (k+1+1)*unit+0 := by
      rw [Nat.succ_mul (k+1) unit, Nat.succ_mul k unit, Nat.add_zero, Nat.add_assoc]
    rw [carry, normal_units _ _ (by decide), Nat.add_zero, Nat.pow_succ,
      ← Nat.mul_assoc, Nat.mul_two, Nat.add_mul]
  · have fits : m-unit < unit := by
      have t : unit+(m-unit) < unit+unit := by rw [Nat.add_sub_of_le lo]; exact small
      exact Nat.lt_of_add_lt_add_left t
    have parts : k*unit+m = (k+1)*unit+(m-unit) := by
      rw [Nat.succ_mul k unit,Nat.add_assoc,Nat.add_sub_of_le lo]
    rw [parts,normal_units _ _ fits,Nat.add_sub_of_le lo]

theorem subnormal_interval {m : Nat} (h : m ≤ unit) : units m = m := by
  rcases Nat.eq_or_lt_of_le h with eq | lt
  · rw [eq]; decide
  · rw [units]
    dsimp only
    rw [Nat.div_eq_of_lt lt, Nat.mod_eq_of_lt lt, ite_eq_left rfl]

-- Locate the greatest raw magnitude whose exact units fit a nonnegative
-- integer budget q. The exponent gives the bucket, so no search is needed.
def lower (q : Nat) : Nat :=
  let shift := q.log2 - 52
  shift * unit + q / 2^shift

theorem lower_bracket (q : Nat) :
    units (lower q) ≤ q ∧ q < units (lower q + 1) := by
  by_cases low : q < unit
  · have zero : q.log2 - 52 = 0 := by
      by_cases h : q = 0
      · rw [h]; decide
      · exact Nat.sub_eq_zero_of_le (Nat.le_of_lt ((Nat.log2_lt h).mpr low))
    have eq : lower q = q := by
      rw [lower]
      dsimp only
      rw [zero,Nat.zero_mul,Nat.zero_add,Nat.pow_zero,Nat.div_one]
    rw [eq,subnormal_interval (Nat.le_of_lt low),subnormal_interval (show q+1 ≤ unit from low)]
    exact ⟨Nat.le_refl _,Nat.lt_succ_self _⟩
  · have large := Nat.le_of_not_gt low
    have nz := Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 0 < unit) large)
    have e : 52 ≤ q.log2 := (Nat.le_log2 nz).mpr large
    let k := q.log2 - 52
    have hk : 52 + k = q.log2 := Nat.add_sub_of_le e
    have pos : 0 < 2^k := Nat.pow_pos (by decide)
    have lo : unit ≤ q / 2^k := by
      rw [Nat.le_div_iff_mul_le pos,unit,← Nat.pow_add,hk]
      exact Nat.log2_self_le nz
    have hi : q / 2^k < unit + unit := by
      rw [Nat.div_lt_iff_lt_mul pos,Nat.add_mul,unit,← Nat.pow_add,hk,← Nat.mul_two,← Nat.pow_succ]
      exact Nat.lt_log2_self
    change units (k*unit + q/2^k) ≤ q ∧ q < units (k*unit + q/2^k + 1)
    rw [Nat.add_assoc,normal_interval k lo (Nat.le_of_lt hi),
      normal_interval k (Nat.le_succ_of_le lo) hi]
    exact ⟨Nat.div_mul_le_self _ _,by rw [Nat.mul_comm]; exact Nat.lt_mul_div_succ q pos⟩

def point (d m : Nat) := units m * d

theorem point_lt {d : Nat} (positive : 0 < d) {a b : Nat} (h : a < b) :
    point d a < point d b :=
  Nat.mul_lt_mul_of_pos_right ((units_lt a b).mpr h) positive

theorem point_le {d : Nat} (positive : 0 < d) {a b : Nat} (h : a ≤ b) :
    point d a ≤ point d b := by
  rcases Nat.eq_or_lt_of_le h with rfl|lt
  · exact Nat.le_refl _
  · exact Nat.le_of_lt (point_lt positive lt)

theorem bracket (t : Nat) {d : Nat} (positive : 0 < d) :
    point d (lower (t / d)) ≤ t ∧ t < point d (lower (t / d) + 1) := by
  obtain ⟨lo,hi⟩ := lower_bracket (t / d)
  exact ⟨(Nat.le_div_iff_mul_le positive).mp lo,(Nat.div_lt_iff_lt_mul positive).mp hi⟩

end JsProof.Test262.Decimal
