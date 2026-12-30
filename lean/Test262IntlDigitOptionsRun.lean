import Test262IntlDigitOptionsRead
import Test262IntlDigitOptionsMoney
import Test262IntlDigitOptionsCalls

/-!
Every tested constructor is evaluated. A failed read, a mismatched
exception, or an unsupported property layout cannot pass a trial.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDigitOptions
open Values Objects


def Trial.Proved : Trial → Prop
  | .limits side good bad =>
    Returned .missing (endpoint side good) ∧ Failed .missing (endpoint side bad) false
  | .amount code value n => Currency code value n
  | .reject xs kind => Failed .empty xs kind

theorem proved {t : Trial} (ok : t.valid = true) : t.Proved := by
  cases t with
  | limits side good bad =>
    rw [Trial.valid,Bool.and_eq_true] at ok
    exact ⟨returned _ ok.1,failed _ ok.2⟩
  | amount code value n => exact amount ok
  | reject xs kind => exact failed _ ok

def Passed (xs : Program) := xs.isEmpty = false ∧ ∀ t ∈ xs, t.Proved

theorem verified {p} (ok : verify p = true) : Passed p := by
  rw [verify,Bool.and_eq_true,Bool.not_eq_true'] at ok
  exact ⟨ok.1,fun t mem => proved ((Values.checked_all _ _).mp ok.2 t mem)⟩
end JsProof.Test262.IntlDigitOptions
