import ObjectIntlSignInput
import Test262NumberTextWitness
import Test262Reflexivity

/-!
Certify literal decoding, unary negation and Number::toString before the
service receives each finite argument. Negative zero bypasses conversion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlSign
open Values Objects


open Intl.Sign
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 4096

theorem decoded (x : Magnitude) : NumericText.toNumber x.literal = some x.number := by
  cases x <;> kernel_rfl

theorem spelling (b : Bool) (x : Magnitude) (h : Operand.number (.finite b x) ≠ .negZero) :
    NumberText.spelling (Operand.number (.finite b x)) = x.source b := by
  have ok : NumberText.Witness.accepts (Operand.number (.finite b x)) (x.source b) = true := by
    cases b <;> cases x <;> first | exact False.elim (h rfl) | kernel_rfl
  exact (NumberText.render_iff.mp (NumberText.Witness.rendered ok)).1

inductive Argument : Operand → Prop where
  | nan : Operand.number .nan = .nan → Argument .nan
  | infinity : Operand.number (.infinity b) = withSign b .posInfinity → Argument (.infinity b)
  | finite {x : Magnitude} {b : Bool} : NumericText.toNumber x.literal = some x.number →
      Operand.number (.finite b x) = withSign b x.number →
      Intl.Round.Exact (x.source b) (x.decimal b) →
      (Operand.number (.finite b x) = .negZero ∧ x.decimal b = ⟨true,0,0⟩ ∨
        NumberText.spelling (Operand.number (.finite b x)) = x.source b) →
      Argument (.finite b x)

theorem argument (arg : Operand) : Argument arg := by
  cases arg with
  | nan => exact .nan rfl
  | infinity b => exact .infinity rfl
  | finite b x =>
    refine .finite (decoded x) rfl (represented b x) ?_
    by_cases h : Operand.number (.finite b x) = .negZero
    · refine .inl ⟨h,?_⟩
      have code : Operand.number (.finite b x) = Number.negZero → x.decimal b = ⟨true,0,0⟩ := by
        apply of_decide_eq_true
        cases b <;> cases x <;> kernel_rfl
      exact code h
    · exact .inr (spelling b x h)

end JsProof.Test262.IntlSign
