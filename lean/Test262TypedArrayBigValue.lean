import Test262BigIntConversion
import Test262TypedArrayUpdate

/-! ECMA-262 (2025) §10.4.5.18 calls ToBigInt even if the index is
invalid. The admitted Math.pow operands are pure Number literals.
The conclusion holds for *every* Number that the implementation may
return, independently of its approximation to the power. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.TypedArrayBigConversion
open Objects
open Values (Number Datum)
open BigIntConversion (Converted toBigInt)

inductive Operand where
  | literal (v : Objects.Value)
  | power (base exponent : Number)
  deriving Repr, Lean.ToExpr

inductive Provides : Operand → Objects.Value → Prop where
  | literal : Provides (.literal v) v
  | power : Provides (.power x y) (.primitive (.number n))

def Output (x : Operand) (r : BigIntConversion.Result) :=
  ∀ v, Provides x v → Converted v r

def convert : Operand → Option BigIntConversion.Result
  | .literal v => toBigInt v
  | .power .. => some .typeError

theorem supplied (x : Operand) : ∃ v, Provides x v := by
  cases x with
  | literal => exact ⟨_,.literal⟩
  | power => exact ⟨.primitive (.number .posZero),.power⟩

theorem output_iff : convert x = some r ↔ Output x r := by
  constructor
  · intro run _ input
    cases input with
    | literal => exact BigIntConversion.conversion_iff.mp run
    | power => cases run; exact .number
  · intro out
    cases x with
    | literal => exact BigIntConversion.conversion_iff.mpr (out _ .literal)
    | power =>
      have witness := out (.primitive (.number .posZero)) .power
      cases witness
      rfl

theorem single (a : Output x left) (b : Output x right) : left = right :=
  Option.some.inj ((output_iff.mpr a).symm.trans (output_iff.mpr b))

theorem no_rounding :
    Output (.literal (.primitive (.text s))) (.value z) ↔ BigIntText.Literal s z := by
  rw [← output_iff,convert,BigIntConversion.string_value]

theorem malformed :
    Output (.literal (.primitive (.text s))) .syntaxError ↔ ∀ z, ¬ BigIntText.Literal s z := by
  rw [← output_iff,convert,BigIntConversion.string_error]

theorem number_result (x y n : Number) :
    Provides (.power x y) (.primitive (.number n)) ∧ Output (.power x y) .typeError :=
  ⟨.power,output_iff.mp rfl⟩

end JsProof.Test262.TypedArrayBigConversion
