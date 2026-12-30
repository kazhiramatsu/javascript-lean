import ObjectIntlNumberUnitSyntax
import ObjectIntlResultField
import ObjectIntlRecordRead

/-!
ECMA-402 §16.1.3. Validate currency even for non-currency styles. Do not touch unit until currency validation has succeeded. Defaults and the presence of a property whose value is undefined remain distinct in the input.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.NumberUnit
open Values (Text)
open Options (ascii)
open Locales (text)

inductive Style where
  | omitted | undef | decimal | percent | money | measure
  deriving Repr, DecidableEq, Lean.ToExpr

def Style.name : Style → String
  | .omitted | .undef | .decimal => "decimal"
  | .percent => "percent"
  | .money => "currency"
  | .measure => "unit"

structure Input where
  style : Style
  cash : Option Text := none
  measure : Option Text := none
  deriving Repr, Lean.ToExpr

inductive Verdict where
  | noCurrency | malformedCurrency | noUnit | malformedUnit | ready
  deriving DecidableEq, Repr, Lean.ToExpr

def international (x : Input) : Verdict :=
  match x.cash with
  | none => if x.style = .money then .noCurrency else .ready
  | some raw => if currency raw then .ready else .malformedCurrency

def measurement (x : Input) : Verdict :=
  match x.measure with
  | none => if x.style = .measure then .noUnit else .ready
  | some raw => if wellFormed raw then .ready else .malformedUnit

def run (x : Input) := if international x = .ready then measurement x else international x

structure Compatible (x : Input) : Prop where
  optional : x.cash = none → x.style ≠ .money
  valid : ∀ code, x.cash = some code → Currency code

structure Selected (x : Input) : Prop where
  optional : x.measure = none → x.style ≠ .measure
  valid : ∀ code, x.measure = some code → Legal code

inductive Decision (x : Input) : Verdict → Prop where
  | missingCurrency : x.cash = none → x.style = .money → Decision x .noCurrency
  | badCurrency : x.cash = some code → ¬Currency code → Decision x .malformedCurrency
  | missingUnit : Compatible x → x.measure = none → x.style = .measure → Decision x .noUnit
  | badUnit : Compatible x → x.measure = some code → ¬Legal code → Decision x .malformedUnit
  | normal : Compatible x → Selected x → Decision x .ready

theorem later {x : Input} (ok : Compatible x) : Decision x (measurement x) := by
  rw [measurement]
  cases field : x.measure with
  | none =>
    dsimp only
    split
    next yes => exact .missingUnit ok field yes
    next no =>
      refine .normal ok ⟨fun _ => no,?_⟩
      intro code given
      rw [field] at given
      cases given
  | some code =>
    dsimp only
    split
    next yes =>
      refine .normal ok ⟨?_,?_⟩
      · intro unused;rw [field] at unused;cases unused
      · intro c given
        rw [field] at given
        cases given
        exact wellFormed_iff.mp yes
    next no => exact .badUnit ok field (fun good => no (wellFormed_iff.mpr good))

theorem decided (x : Input) : Decision x (run x) := by
  rw [run,international]
  cases field : x.cash with
  | none =>
    dsimp only
    split
    next yes => exact .missingCurrency field yes
    next no =>
      refine later ⟨fun _ => no,?_⟩
      intro code given
      rw [field] at given
      cases given
  | some code =>
    dsimp only
    split
    next yes =>
      refine later ⟨?_,?_⟩
      · intro unused;rw [field] at unused;cases unused
      · intro c given
        rw [field] at given
        cases given
        exact currency_iff.mp yes
    next no => exact .badCurrency field (fun good => no (currency_iff.mpr good))

def throughCurrency := ["style","currency"]
def throughUnit := throughCurrency ++ ["currencyDisplay","currencySign","unit"]
def full := throughUnit ++ ["unitDisplay"]
def Verdict.reads : Verdict → List String
  | .noCurrency | .malformedCurrency => throughCurrency
  | .noUnit | .malformedUnit => throughUnit
  | .ready => full

def moneySlot (x : Input) :=
  if x.style = .money then x.cash.map (text ∘ upper) else none
def unitSlot (x : Input) :=
  if x.style = .measure then x.measure.map text else none

structure Projected (x : Input) : Prop where
  successful : Decision x .ready
  style : ResultField.Fresh "style" (some (text (ascii x.style.name)))
  currency : ResultField.Fresh "currency" (moneySlot x)
  unit : ResultField.Fresh "unit" (unitSlot x)

theorem projected {x} (ok : run x = .ready) : Projected x :=
  ⟨ok ▸ decided x,ResultField.fresh ..,ResultField.fresh ..,ResultField.fresh ..⟩

end JsProof.Objects.Intl.NumberUnit
