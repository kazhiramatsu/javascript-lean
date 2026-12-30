import Test262IntlNumberUnitRead
import ObjectIntlNumberUnitVisit
import Test262IntlDisplayRealm

/-!
The two conflicting style cases stop at currency and read no unit. Both the exception constructor and the interrupted key schedule are part of the result.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlNumberUnit
open Values Objects


open Intl.NumberUnit
open Intl.Options (ascii)

def unitCheck (raw : Text) := matchesVerdict (unitEntry raw) .malformedUnit
def body : Program → Bool
  | .order u c => matchesVerdict ⟨.money,none,some u⟩ .noCurrency &&
      matchesVerdict ⟨.measure,some c,none⟩ .malformedCurrency
  | .codes good xs => checkTable (checkCode good) xs
  | .units xs => checkTable unitCheck xs

def Outcomes : Program → Prop
  | .order u c => Executed ⟨.money,none,some u⟩ .noCurrency ∧
      Executed ⟨.measure,some c,none⟩ .malformedCurrency ∧
      Verdict.noCurrency.reads = ["style","currency"] ∧
      Verdict.malformedCurrency.reads = ["style","currency"]
  | .codes good xs => Intl.LanguageId.Normal german german ∧ german.render = ascii "de-DE" ∧
      xs.isEmpty = false ∧ Traversed (Code good) xs
  | .units xs => xs.isEmpty = false ∧ Traversed (fun x => Executed (unitEntry x) .malformedUnit) xs

theorem executed {p : Program} (ok : body p = true) : Outcomes p := by
  cases p with
  | order u c =>
    rw [body,Bool.and_eq_true] at ok
    exact ⟨executes ok.1,executes ok.2,rfl,rfl⟩
  | codes good xs =>
    exact ⟨normalized.1,normalized.2,checkedTable (f:=checkCode good) ok (fun _ => code)⟩
  | units xs =>
    exact checkedTable (f:=unitCheck) ok (fun _ => executes)

def verify (p : Program) := IntlDisplay.available .number && body p

structure Passed (p : Program) : Prop where
  allocation : IntlDisplay.Instance .number
  result : Outcomes p

theorem verified {p} (ok : verify p = true) : Passed p := by
  rw [verify,Bool.and_eq_true] at ok
  exact ⟨IntlDisplay.instanceOf ok.1,executed ok.2⟩

end JsProof.Test262.IntlNumberUnit
