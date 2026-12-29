import Test262DecimalEquiv

/-!
Work in subnormal units. Every multiple of 1/32 below 512 is exactly representable. Nearest rounding is at least as accurate as the grid point immediately below the target. This deliberately coarse error bound avoids enumerating the binary64 encodings.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.MathRound
open JsProof.Values
open Binary64 (units infinity unit)
open Decimal (scale lower rank)

theorem factor_right {x y a : Nat} (lt : x*a < y*a) : x < y :=
  Nat.lt_of_not_ge (fun le => Nat.not_lt_of_ge (Nat.mul_le_mul_right a le) lt)

theorem subtract_left {x y z : Nat} (le : y ≤ x) : x-y < z ↔ x < z+y := by
  rw [← Nat.add_lt_add_iff_right (k:=y),Nat.sub_add_cancel le]

def grid : Nat := 2^1069
def half : Nat := 2^1073
theorem grid_pos : 0 < grid := by decide
theorem half_pos : 0 < half := by decide
theorem half_twice : half + half = scale := by decide
theorem grid_half : grid ∣ half := Nat.pow_dvd_pow 2 (by decide : 1069 ≤ 1073)

theorem grid_point {q : Nat} (small : q < 512*scale) (multiple : grid ∣ q) :
    units (lower q) = q := by
  by_cases zero : q = 0
  · subst q
    rfl
  have nz := Nat.pos_of_ne_zero zero
  have large : unit ≤ q := Nat.le_trans (by decide : unit ≤ grid)
    (Nat.le_of_dvd nz multiple)
  have e : 52 ≤ q.log2 := (Nat.le_log2 zero).mpr large
  have upper : q.log2 < 1083 := (Nat.log2_lt zero).mpr small
  let k := q.log2 - 52
  have hk : 52+k = q.log2 := Nat.add_sub_of_le e
  have bound : k ≤ 1069 := by
    apply Nat.le_of_add_le_add_left (a:=52)
    rw [hk]
    exact Nat.le_trans (Nat.le_of_lt upper) (by decide)
  have divides : 2^k ∣ q := Nat.dvd_trans (Nat.pow_dvd_pow 2 bound) multiple
  have pos : 0 < 2^k := Nat.pow_pos (by decide)
  have lo : unit ≤ q / 2^k := by
    rw [Nat.le_div_iff_mul_le pos,unit,← Nat.pow_add,hk]
    exact Nat.log2_self_le zero
  have hi : q / 2^k < unit+unit := by
    rw [Nat.div_lt_iff_lt_mul pos,Nat.add_mul,unit,← Nat.pow_add,hk,← Nat.mul_two,← Nat.pow_succ]
    exact Nat.lt_log2_self
  exact (Decimal.normal_interval k lo (Nat.le_of_lt hi)).trans (Nat.div_mul_cancel divides)

theorem below {q : Nat} (small : q < 512*scale) : lower q < infinity := by
  apply (Binary64.units_lt _ _).mp
  rw [Decimal.virtual_endpoint]
  exact Nat.lt_trans (Nat.lt_of_le_of_lt (Decimal.lower_bracket q).1 small) (by decide)

def magnitude (t d : Nat) := units (rank t d)

theorem exact {q d : Nat} (small : q < 512*scale) (multiple : grid ∣ q) (pos : 0 < d) :
    magnitude (q*d) d = q := by
  have hit := grid_point small multiple
  have eq : Decimal.point d (lower q) = q*d := congrArg (· * d) hit
  rw [magnitude,← eq,Decimal.rank_exact pos (Nat.le_of_lt (below small)),hit]

theorem near {t d : Nat} (pos : 0 < d) (size : t < 256*scale*d) :
    t < magnitude t d * d + grid*d ∧ magnitude t d * d < t + grid*d := by
  let k := t / (grid*d)
  let q := k*grid
  have low : q*d ≤ t := by
    rw [show q*d = k*(grid*d) from Nat.mul_assoc _ _ _]
    exact Nat.div_mul_le_self t (grid*d)
  have high : t < q*d + grid*d := by
    rw [← Nat.add_mul,show q+grid = (k+1)*grid from (Nat.succ_mul _ _).symm,
      Nat.mul_assoc,Nat.mul_comm (k+1)]
    exact Nat.lt_mul_div_succ t (Nat.mul_pos grid_pos pos)
  have small : q < 512*scale :=
    Nat.lt_trans (factor_right (Nat.lt_of_le_of_lt low size)) (by decide)
  have exactPoint : Decimal.point d (lower q) = q*d :=
    congrArg (· * d) (grid_point small (Nat.dvd_mul_left grid k))
  have cmp := ((Decimal.rank_nearest t pos).2 (lower q) (Nat.le_of_lt (below small))).le
  have err : Binary64.distance t (magnitude t d * d) < grid*d := by
    refine Nat.lt_of_le_of_lt cmp ?_
    rw [Decimal.error,exactPoint,Binary64.distance,Nat.sub_eq_zero_of_le low,Nat.add_zero]
    exact (subtract_left low).mpr ((Nat.add_comm (q*d) (grid*d)) ▸ high)
  rw [Binary64.distance] at err
  have lower : t - magnitude t d*d < grid*d :=
    Nat.lt_of_le_of_lt (Nat.le_add_right _ _) err
  have upper : magnitude t d*d - t < grid*d :=
    Nat.lt_of_le_of_lt (Nat.le_add_left _ _) err
  cases Nat.le_total t (magnitude t d*d) with
  | inl le =>
    refine ⟨Nat.lt_of_le_of_lt le (Nat.lt_add_of_pos_right (Nat.mul_pos grid_pos pos)),?_⟩
    rw [Nat.add_comm t]
    exact (subtract_left le).mp upper
  | inr le =>
    refine ⟨?_,Nat.lt_of_le_of_lt le (Nat.lt_add_of_pos_right (Nat.mul_pos grid_pos pos))⟩
    rw [Nat.add_comm]
    exact (subtract_left le).mp lower

theorem finite {t d : Nat} (negative : Bool) (pos : 0 < d) (size : t < 256*scale*d) :
    (Number.fromMagnitude negative (rank t d)).finiteUnits = some (negative,magnitude t d) := by
  have h := (near pos size).2
  have cap : magnitude t d < 256*scale + grid := by
    apply factor_right (a:=d)
    rw [Nat.add_mul]
    exact Nat.lt_trans h (Nat.add_lt_add_right size _)
  have inside : rank t d < infinity := by
    apply (Binary64.units_lt _ _).mp
    rw [Decimal.virtual_endpoint]
    exact Nat.lt_trans cap (by decide)
  rw [Number.fromMagnitude,dite_eq_left (Nat.le_of_lt inside),Number.finiteUnits,ite_eq_left inside]
  rfl

end JsProof.Test262.MathRound
