import Test262IntlCurrencyBaseRead
import Test262IntlDisplayRealm
import ObjectIntlCurrencyBaseLoop

/-!
Condition only on the base-tag syntax of the default locale. All extension choices, codes, valid and invalid conversions have separate outcomes.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlCurrencyBase
open Values Objects


open Intl.CurrencyBase (accepts Accepted Missing missingCode Tested tested)
open Intl.NumberUnit (Executed)

def check : Program → Bool
  | .missing => true
  | .values good bad =>
    Intl.CurrencyBase.verify true good && Intl.CurrencyBase.verify false bad

def ResultFor (s : Text) : Program → Prop
  | .missing => Missing s false ∧ Missing s true
  | .values good bad => Tested s true good ∧ Tested s false bad

def verify (p : Program) := IntlDisplay.available .number && check p

structure Passed (p : Program) : Prop where
  initialized : IntlDisplay.Instance .number
  original : Executed ⟨.omitted,none,none⟩ .ready
  result : ∀ s, accepts s = true → Accepted s ∧ ResultFor s p

theorem verified {p} (ok : verify p = true) : Passed p := by
  rw [verify,Bool.and_eq_true] at ok
  refine ⟨IntlDisplay.instanceOf ok.1,Intl.NumberUnit.executes rfl,?_⟩
  intro s lang
  have good := Intl.CurrencyBase.accepted lang
  refine ⟨good,?_⟩
  cases p with
  | missing => exact ⟨missingCode good false,missingCode good true⟩
  | values yes no =>
    have both := (Bool.and_eq_true _ _).mp ok.2
    exact ⟨tested good both.1,tested good both.2⟩

end JsProof.Test262.IntlCurrencyBase
