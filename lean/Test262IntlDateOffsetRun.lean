import Test262IntlDateOffsetRead
import ObjectIntlDateOffsetReject
import Test262IntlDisplayRealm

/-!
At least one call is required. Quantify over all synchronous exception attempts in source order.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDateOffset
open Values Objects


open Intl.DateOffset

def verify (p : Program) :=
  IntlDisplay.available .dateTime && decide (p.inputs ≠ []) && p.inputs.all (check p.explicit)

structure Passed (p : Program) : Prop where
  ctor : IntlDisplay.Instance .dateTime
  actual : p.inputs ≠ []
  attempts : ∀ r, Attempts r p.explicit p.inputs Intl.NumericAbrupt.base

theorem verified {p : Program} (ok : verify p = true) : Passed p := by
  rw [verify,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ⟨IntlDisplay.instanceOf ok.1.1,ok.1.2,fun r => all ok.2 r Intl.NumericAbrupt.ready⟩
end JsProof.Test262.IntlDateOffset
