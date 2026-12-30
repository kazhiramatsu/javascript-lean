import Test262TemporalMonthExclusionDigits

/-!
Continue through the last candidate. The failing comparison is
checked on the exact value written by the final postfix increment.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalMonthExclusion
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Civil MonthBound
open TemporalMonthBound (Mode excluded LiteralObject OptionsObject)
open TemporalInvalid (Realm Site Live)
open TemporalLunarDelta (numeric)
open GeneratorMeta (ascii key)
open Objects.Intl

theorem counter7 : Counter 7 := by constructor <;> kernel_rfl
theorem counter8 : Counter 8 := by constructor <;> kernel_rfl
theorem counter9 : Counter 9 := by constructor <;> kernel_rfl
theorem counter10 : Counter 10 := by constructor <;> kernel_rfl
theorem counter11 : Counter 11 := by constructor <;> kernel_rfl
theorem counter12 : Counter 12 := by constructor <;> kernel_rfl

theorem counter {n : Nat} (a : 0 < n) (b : n ≤ 12) : Counter n := by
  match n with
  | 0 => exact False.elim ((Nat.lt_irrefl _) a)
  | 1 => exact counter1
  | 2 => exact counter2
  | 3 => exact counter3
  | 4 => exact counter4
  | 5 => exact counter5
  | 6 => exact counter6
  | 7 => exact counter7
  | 8 => exact counter8
  | 9 => exact counter9
  | 10 => exact counter10
  | 11 => exact counter11
  | 12 => exact counter12
  | k + 13 => exact False.elim (Nat.not_lt_of_ge b
      (Nat.le_trans (Nat.le_refl 13) (Nat.le_add_left 13 k)))

theorem done : Number.le (.ofNat 13) (.ofNat 12) = false := by kernel_rfl

end JsProof.Test262.TemporalMonthExclusion
