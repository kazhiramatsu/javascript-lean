import ObjectIntlExponentInput
import Test262NumberTextWitness
import Test262Reflexivity

/-!
The input decimal equations must hold for the JS Number actually received,
including the spelling used to evaluate the diagnostic templates.
The supplied bits are hints and are checked against the source literals.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlExponent
open Values Objects


open Intl.Exponent
open Intl.Options (ascii)
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 4096

theorem encoded (n : Sample) :
    NumericText.toNumber (ascii n.text) = some n.number ∧
    NumberText.spelling n.number = ascii n.text := by
  have accept : NumberText.Witness.accepts n.number (ascii n.text) = true := by
    cases n <;> kernel_rfl
  have actual := NumberText.render_iff.mp (NumberText.Witness.rendered accept)
  have nonzero : NumberText.canonical n.number = n.number := by cases n <;> kernel_rfl
  exact ⟨actual.2.trans (congrArg some nonzero),actual.1⟩

structure Received (x : Input) : Prop where
  label : NumberText.spelling x.number = x.label
  finite : ∀ n, x = .finite n →
    NumericText.toNumber (ascii n.text) = some x.number ∧ Intl.Round.Exact x.label n.decimal

theorem received (x : Input) : Received x := by
  constructor
  · cases x with
    | finite n => exact (encoded n).2
    | infinity b => cases b <;> kernel_rfl
    | nan => kernel_rfl
  · intro n eq
    cases eq
    exact ⟨(encoded n).1,n.exact⟩

end JsProof.Test262.IntlExponent
