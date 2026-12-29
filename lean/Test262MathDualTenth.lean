import Test262MathDualInteger

/-!
Link the evaluator for Number division to rounding of the exact ratio i/10. The numerator and denominator use a common power-of-two scale and the signs include zero.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.MathDual
open JsProof.Values JsProof.Objects
open Compound.ArithmeticNumber (sum quotient)
open NumberOps (numerator scale)


def tenth (i : Int) :=
  Number.fromMagnitude (decide (i < 0)) (Decimal.rank (i.natAbs * Decimal.scale) 10)

theorem scaled (negative : Bool) (n : Nat) :
    Decimal.ofRatio negative (n * scale) (10 * scale) =
      Decimal.ofRatio negative n 10 := by
  apply Decimal.ofRatio_congr negative (Nat.mul_pos (by decide) NumberOps.scale_pos) (by decide)
  rw [Nat.mul_right_comm n,Nat.mul_assoc]

theorem divided (small : Small i) : quotient (.ofInt i) (.ofInt 10) = some (tenth i) := by
  have ten : Small 10 := by decide
  have nonzero : (Number.ofInt 10).isZero = false := rfl
  rw [quotient,numeric small,numeric ten,finite small,finite ten,nonzero,units small,units ten]
  dsimp only [Bind.bind,Option.bind,Bool.false_or,Bool.not_true,Bool.false_eq_true,↓reduceIte]
  rw [sign small,sign ten,Int.natAbs_mul,Int.natAbs_mul]
  have flag : (decide (i < 0) != decide ((10 : Int) < 0)) = decide (i < 0) := by
    cases decide (i < 0) <;> rfl
  rw [flag]
  exact scaled _ i.natAbs

theorem rounded (i : Int) :
    Decimal.Rounded (decide (i < 0)) i.natAbs 10 (tenth i) :=
  (Decimal.ofRatio_iff _ _ _ _).mp rfl

theorem tenth_div (small : Small i) :
    quotient (.ofInt i) (.ofInt 10) = some y ↔
      Decimal.Rounded (decide (i < 0)) i.natAbs 10 y := by
  rw [divided small]
  exact ⟨fun eq => (Option.some.inj eq) ▸ rounded i,
    fun q => congrArg some ((rounded i).unique q)⟩

end JsProof.Test262.MathDual
