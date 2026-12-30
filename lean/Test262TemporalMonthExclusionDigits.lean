import Test262CompoundNumbers
import Test262NumberText
import Test262Reflexivity
import NumberOrder
import ObjectStringCopies
import Test262TemporalMonthBound
import Test262TemporalChainVars

/-!
Check the for-loop's binary64 comparison, strict equality, postfix
increment and Number::toString. StringPad operates on the resulting
UTF-16 digits before the literal prefix and suffix are joined.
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

open Compound.ArithmeticNumber (sum)

def leap (n : Nat) : Code := ⟨n,true⟩
def generated (n : Nat) : Text :=
  77 :: Strings.Build.pad .start (NumberText.digits n) 2 [48] ++ [76]

structure Counter (n : Nat) : Prop where
  looping : Number.le (.ofNat n) (.ofNat 12) = true
  skip : Number.strictEqual (.ofNat n) (.ofNat 5) = decide (n = 5)
  increment : sum (.ofNat n) (.ofNat 1) = some (.ofNat (n+1))
  printed : NumberText.render (.ofNat n) = some (NumberText.digits n)
  interpolated : generated n = ascii (leap n).text

theorem counter1 : Counter 1 := by constructor <;> kernel_rfl
theorem counter2 : Counter 2 := by constructor <;> kernel_rfl
theorem counter3 : Counter 3 := by constructor <;> kernel_rfl
theorem counter4 : Counter 4 := by constructor <;> kernel_rfl
theorem counter5 : Counter 5 := by constructor <;> kernel_rfl
theorem counter6 : Counter 6 := by constructor <;> kernel_rfl

end JsProof.Test262.TemporalMonthExclusion
