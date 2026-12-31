import ObjectIntlDayPeriodClock
import Test262NumberTextWitness

/-!
The hour in the assertion uses String on a Number, or string
concatenation. For the small positive integer domain, evaluate the
binary64 decimal renderer, including the reverse parse check.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.DayPeriod
open JsProof.Test262
open Values (Number)
set_option exponentiation.threshold 4096
def numeral (n : Nat) :=
  NumberText.Witness.accepts (.ofNat n) (spelled n)

private theorem d1 : numeral 1 = true := by kernel_rfl
private theorem d2 : numeral 2 = true := by kernel_rfl
private theorem d3 : numeral 3 = true := by kernel_rfl
private theorem d4 : numeral 4 = true := by kernel_rfl
private theorem d5 : numeral 5 = true := by kernel_rfl
private theorem d6 : numeral 6 = true := by kernel_rfl
private theorem d7 : numeral 7 = true := by kernel_rfl
private theorem d8 : numeral 8 = true := by kernel_rfl
private theorem d9 : numeral 9 = true := by kernel_rfl
private theorem d10 : numeral 10 = true := by kernel_rfl
private theorem d11 : numeral 11 = true := by kernel_rfl
private theorem d12 : numeral 12 = true := by kernel_rfl

theorem small {h} (hit : h ∈ hours) : 0 < sourceHour h ∧ sourceHour h < 13 :=
  of_decide_eq_true ((Values.checked_all (fun x =>
    decide (0 < sourceHour x ∧ sourceHour x < 13)) hours).mp (by kernel_rfl) h hit)

theorem rendered (n : Nat) (ok : 0 < n ∧ n < 13) : numeral n = true := by
  match n with
  | 0 => exact False.elim (Nat.not_lt_zero _ ok.1)
  | 1 => exact d1
  | 2 => exact d2
  | 3 => exact d3
  | 4 => exact d4
  | 5 => exact d5
  | 6 => exact d6
  | 7 => exact d7
  | 8 => exact d8
  | 9 => exact d9
  | 10 => exact d10
  | 11 => exact d11
  | 12 => exact d12
  | n+13 => exact False.elim (Nat.not_lt_of_ge (Nat.le_add_left _ n) ok.2)

theorem canonical {h} (hit : h ∈ hours) :
    NumberText.render (Number.ofNat (sourceHour h)) = some (spelled (sourceHour h)) :=
  NumberText.Witness.rendered (rendered _ (small hit))

end JsProof.Objects.Intl.DayPeriod
