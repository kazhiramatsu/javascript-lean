import Test262IntlDateConflictMessage
import ObjectIntlDateConflictEffect
import Test262IntlDisplayRealm

/-!
Each row plans its message before entering the callback. Both literal construction orders use the complete sequence of getters and direct TypeError comparison.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDateConflict
open Values Objects


open Intl.DateConflict
def verify (p : Program) :=
  IntlDisplay.available .dateTime && decide (p.calls ≠ []) &&
    p.calls.all (printable p.computed) && p.calls.all valid

theorem labels {computed xs} (ok : List.all xs (printable computed) = true) :
    Intl.NumericAbrupt.Every (Message computed) xs := by
  induction xs with
  | nil => exact .done
  | cons x xs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    exact .next (diagnostic ok.1) (ih ok.2)

structure Passed (p : Program) : Prop where
  owner : IntlDisplay.Instance .dateTime
  actual : p.calls ≠ []
  messages : Intl.NumericAbrupt.Every (Message p.computed) p.calls
  attempts : Attempts p.computed p.calls Intl.NumericAbrupt.base

theorem verified {p : Program} (ok : verify p = true) : Passed p := by
  rw [verify,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ⟨IntlDisplay.instanceOf ok.1.1.1,ok.1.1.2,labels ok.1.2,
    Intl.DateConflict.all ok.2 _ Intl.NumericAbrupt.ready⟩
end JsProof.Test262.IntlDateConflict
