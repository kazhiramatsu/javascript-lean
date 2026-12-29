import Test262GradualUnderflowGrid

/-!
The loop stores a value before multiplying it. Every transition through normal and subnormal powers is exact until the tie halfway between the smallest positive value and positive zero. The zero tail includes the final multiplication after index 1075.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.GradualUnderflow
open Values (Text Number)
open Values.Binary64 (infinity unit units)
open Decimal (scale scale_pos)
open GeneratorMeta (V key num unpack repack)
open AnnexProperty (allowed permit)

def half := ulpPower 1073
def twice := Number.ofNat 2
def smallest := ulpPower 0

theorem half_units : half.finiteUnits = some (false,2^1073) := exact_power (by decide)
theorem two_units : twice.finiteUnits = some (false,2^1075) := by kernel_rfl

theorem forward (bound : k+1 ≤ 2097) :
    ObjectBox.numeric true (ulpPower (k+1)) half = some (ulpPower k) := by
  refine exact_product (exact_power bound) half_units
    (exact_power (Nat.le_of_succ_le bound)) ?_
  rw [← Nat.pow_add,scale,← Nat.pow_add]

theorem backward (bound : k+1 ≤ 2097) :
    ObjectBox.numeric true (ulpPower k) twice = some (ulpPower (k+1)) := by
  refine exact_product (exact_power (Nat.le_of_succ_le bound)) two_units
    (exact_power bound) ?_
  rw [← Nat.pow_add,scale,← Nat.pow_add]

theorem tie : ObjectBox.numeric true smallest half = some Number.posZero := by kernel_rfl

theorem even_choice :
    Decimal.Rounded false (2^0 * 2^1073) (scale*scale) Number.posZero ∧
    Decimal.error ((2^0 * 2^1073) * scale) (scale*scale) 0 =
      Decimal.error ((2^0 * 2^1073) * scale) (scale*scale) 1 ∧
    Decimal.significandAt 0 % 2 = 0 ∧ Decimal.significandAt 1 % 2 = 1 :=
  ⟨(ratio_iff (exact_power (by decide : 0 ≤ 2097)) half_units).mp tie,
    by kernel_rfl,rfl,rfl⟩

theorem zero : ObjectBox.numeric true Number.posZero half = some Number.posZero := by kernel_rfl

def sample (i : Nat) := if i ≤ 1074 then ulpPower (1074-i) else Number.posZero

theorem start : sample 0 = Number.ofNat 1 := by kernel_rfl
theorem at_min : sample 1074 = smallest := by kernel_rfl
theorem at_zero (beyond : 1074 < i) : sample i = Number.posZero :=
  ite_eq_right (Nat.not_le.mpr beyond)

theorem exact (inside : i ≤ 1074) :
    (sample i).finiteUnits = some (false,2^(1074-i)) := by
  rw [sample,ite_eq_left inside]
  exact exact_power (Nat.le_trans (Nat.sub_le ..) (by decide))

theorem nonzero (inside : i ≤ 1074) :
    (sample i).strictEqual Number.posZero = false := by
  rw [sample,ite_eq_left inside]
  exact strict_nonzero (Nat.le_trans (Nat.sub_le ..) (by decide))

theorem reflexive (inside : i ≤ 1074) :
    (sample i).strictEqual (sample i) = true :=
  (Number.strictEqual_self _).mpr (not_nan (exact inside))

theorem inverse (inside : i < 1074) :
    ObjectBox.numeric true (sample i) half = some (sample (i+1)) ∧
    ObjectBox.numeric true (sample (i+1)) twice = some (sample i) := by
  have pattern : 1074 - i = (1074 - (i+1)) + 1 := by
    rw [← Nat.sub_sub]
    exact (Nat.sub_add_cancel (Nat.sub_pos_of_lt inside)).symm
  have bound : 1074-(i+1)+1 ≤ 2097 := Nat.le_trans
    (Nat.succ_le_succ (Nat.sub_le ..)) (by decide)
  rw [sample,sample,ite_eq_left (Nat.le_of_lt inside),ite_eq_left (show i+1 ≤ 1074 from inside),pattern]
  exact ⟨forward bound,backward bound⟩

theorem next (i : Nat) :
    ObjectBox.numeric true (sample i) half = some (sample (i+1)) := by
  rcases Nat.lt_trichotomy i 1074 with below|rfl|above
  · exact (inverse below).1
  · rw [at_min,at_zero (by decide)]; exact tie
  · rw [at_zero above,at_zero (Nat.lt_succ_of_lt above)]; exact zero

theorem adjacent (inside : i ≤ 1074) (positive : 0 < i) :
    (sample i).strictEqual .posZero = false ∧
    ∃ z, ObjectBox.numeric true (sample i) twice = some z ∧
      (sample (i-1)).strictEqual z = true := by
  cases i with
  | zero => cases positive
  | succ j =>
    exact ⟨nonzero inside,_,(inverse inside).2,reflexive (Nat.le_of_succ_le inside)⟩

end JsProof.Test262.GradualUnderflow
