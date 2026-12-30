import Test262IntlSanctionedRead
import ObjectIntlSanctionedLoop
import Test262IntlDisplayRealm

/-!
All styles validate supplied unit identifiers. Missing currency takes precedence over a malformed unit. Percent does not acquire the unit field.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlSanctioned
open Values Objects


open Intl.NumberUnit
open Intl.Sanctioned (checks Covered Configured accepted)
open Intl.Options (ascii)
open Intl.Locales (text)

def miss : Input := ⟨.measure,none,none⟩
def pct : Input := ⟨.percent,none,none⟩

def bad (s : Text) :=
  matchesVerdict ⟨.undef,none,some s⟩ .malformedUnit &&
  matchesVerdict ⟨.decimal,none,some s⟩ .malformedUnit &&
  matchesVerdict (unitEntry s) .malformedUnit &&
  matchesVerdict ⟨.money,none,some s⟩ .noCurrency &&
  matchesVerdict ⟨.money,some (ascii "USD"),some s⟩ .malformedUnit

structure Rejected (s : Text) : Prop where
  supplied : Executed ⟨.undef,none,some s⟩ .malformedUnit
  decimal : Executed ⟨.decimal,none,some s⟩ .malformedUnit
  unit : Executed (unitEntry s) .malformedUnit
  money : Executed ⟨.money,none,some s⟩ .noCurrency
  usd : Executed ⟨.money,some (ascii "USD"),some s⟩ .malformedUnit
  stopped : (run ⟨.money,none,some s⟩).reads = ["style","currency"]
  invalid : ¬Legal s

theorem rejected {s} (ok : bad s = true) : Rejected s := by
  rw [bad,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at ok
  have u := executes ok.1.1.2
  refine ⟨executes ok.1.1.1.1,executes ok.1.1.1.2,u,executes ok.1.2,executes ok.2,
    (noLater s).2,?_⟩
  cases u.input.decision with
  | badUnit _ already no =>
    cases already
    exact no

def verify (p : Program) := IntlDisplay.available .number && checkTable bad p.invalid

structure Passed (p : Program) : Prop where
  allocation : IntlDisplay.Instance .number
  absent : Executed miss .noUnit
  nonempty : p.invalid.isEmpty = false
  failures : Traversed Rejected p.invalid
  percent : Executed pct .ready
  style : Intl.ResultField.Fresh "style" (some (text (ascii "percent")))
  noUnit : Intl.ResultField.Fresh "unit" none
  units : Covered Configured

theorem verified {p} (ok : verify p = true) : Passed p := by
  rw [verify,Bool.and_eq_true] at ok
  obtain ⟨ne,failures⟩ := checkedTable (P:=Rejected) ok.2 (fun _ => rejected)
  have percent : Executed pct .ready := executes rfl
  have fields := percent.input.observe rfl
  exact ⟨IntlDisplay.instanceOf ok.1,executes rfl,ne,failures,percent,fields.style,
    fields.unit,accepted⟩

end JsProof.Test262.IntlSanctioned
