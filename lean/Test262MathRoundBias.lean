import Test262MathRoundGrid
import ObjectMathRound

/-!
Re-express floor and round on finite nonnegative magnitudes by adding a signed-direction offset before integer division. The negative tie rounds toward positive infinity. The original sign bit remains present even for zero.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.MathRound
open JsProof.Values
open Binary64 (units infinity unit)
open Decimal (scale lower rank)

open MathIntegral (Mode up choose eval)

def mode (round : Bool) : Mode := if round then .round else .floor

def bias (round negative : Bool) :=
  if round then (if negative then half-1 else half)
  else if negative then scale-1 else 0

theorem bias_lt (round negative : Bool) : bias round negative < scale := by
  cases round <;> cases negative <;> decide

theorem strict_offset (positive : 0 < n) : m ≤ k + (n-1) ↔ m+1 ≤ k+n := by
  rw [← Nat.add_le_add_iff_right (n:=1),Nat.add_assoc,Nat.sub_add_cancel positive]

theorem half_up {r} (_range : r < scale) :
    scale-r ≤ r ↔ half ≤ r := by
  rw [Nat.sub_le_iff_le_add,← half_twice]
  refine ⟨fun yes => ?_,fun yes => Nat.add_le_add yes yes⟩
  exact Nat.le_of_not_gt fun lt => Nat.not_lt_of_ge yes (Nat.add_lt_add lt lt)

theorem half_down {r} (range : r < scale) :
    scale-r < r ↔ half < r := by
  rw [subtract_left (Nat.le_of_lt range),← half_twice]
  refine ⟨fun yes => ?_,fun yes => Nat.add_lt_add yes yes⟩
  exact Nat.lt_of_not_ge fun le => Nat.not_lt_of_ge (Nat.add_le_add le le) yes

theorem carry (round negative : Bool) {r : Nat} (nonzero : 0 < r) (bound : r < scale) :
    up negative r (mode round) = decide (scale ≤ r + bias round negative) := by
  cases round <;> cases negative
  · exact (decide_eq_false (Nat.not_le_of_lt bound)).symm
  · have one : scale ≤ r + (scale-1) := (strict_offset Decimal.scale_pos).mpr
      (by rw [Nat.add_comm r]; exact Nat.add_le_add_left nonzero scale)
    exact (decide_eq_true one).symm
  · apply Bool.eq_iff_iff.mpr
    change decide (scale-r ≤ r) = true ↔ decide (scale ≤ r+half) = true
    rw [decide_eq_true_eq,decide_eq_true_eq,half_up bound,← half_twice,Nat.add_le_add_iff_right]
  · apply Bool.eq_iff_iff.mpr
    change decide (scale-r < r) = true ↔ decide (scale ≤ r+(half-1)) = true
    rw [decide_eq_true_eq,decide_eq_true_eq,half_down bound,strict_offset half_pos,
      ← half_twice,Nat.add_right_comm half half 1,Nat.add_le_add_iff_right]
    rfl

theorem shifted_div {b n : Nat} (small : b < scale) :
    (n+b)/scale =
      if scale ≤ n%scale+b then n/scale+1 else n/scale := by
  have split : n/scale * scale + (n%scale+b) = n+b := by
    rw [← Nat.add_assoc,Nat.mul_comm,Nat.div_add_mod]
  split
  next high =>
    apply Nat.div_eq_of_lt_le
    · rw [Nat.succ_mul,← split]
      exact Nat.add_le_add_left high _
    · rw [Nat.succ_mul,Nat.succ_mul,← split,Nat.add_assoc]
      exact Nat.add_lt_add_left (Nat.add_lt_add (Nat.mod_lt n Decimal.scale_pos) small) _
  next low =>
    apply Nat.div_eq_of_lt_le
    · rw [← split]
      exact Nat.le_add_right _ _
    · rw [Nat.succ_mul,← split]
      exact Nat.add_lt_add_left (Nat.lt_of_not_ge low) _

theorem bias_eval (round : Bool) (read : x.finiteUnits = some (s,u)) :
    (eval (mode round) x).finiteUnits = some (s,((u + bias round s)/scale)*scale) := by
  rw [eval,read]
  dsimp only
  rw [show MathIntegral.scale = scale from rfl]
  by_cases integral : u % scale = 0
  · rw [ite_eq_left integral,read,shifted_div (bias_lt round s),integral,Nat.zero_add,
      ite_eq_right (Nat.not_le_of_lt (bias_lt _ _)),
      Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero integral)]
  · rw [ite_eq_right integral]
    have eq : choose (mode round) s u = (u + bias round s)/scale := by
      unfold choose
      change (if up s (u%scale) (mode round) then u/scale+1 else u/scale) = _
      rw [carry round s (Nat.pos_of_ne_zero integral) (Nat.mod_lt _ Decimal.scale_pos),
        shifted_div (bias_lt round s)]
      simp only [decide_eq_true_eq]
    rw [← eq]
    apply MathIntegral.signed_exact
    have small := MathIntegral.nearby read integral
    unfold choose
    split
    · exact small
    · exact Nat.le_trans (Nat.le_succ _) small

end JsProof.Test262.MathRound
