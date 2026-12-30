import ObjectIntlPluralFrench
import ObjectIntlPluralDecimal
import Test262NumberTextWitness
import Test262Reflexivity

/-!
Check the literal and its shortest Number spelling separately. The spelling is the input to both the diagnostic template and ToIntlMathematicalValue on a positive finite Number. Keep call checks separate from the locale-data premise.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlPluralFrench
open Values Objects


open Intl.PluralFrench
open Intl.Options (ascii)
open Intl.MathRange (Category)
set_option maxHeartbeats 1700000
set_option exponentiation.threshold 4096

def number : Term → Number
  | .million => .ofNat 1000000
  | .mixed => .ofNat 1500000
  | .micro => Number.signed false ⟨0x3eb0c6f7a0b5ed8d,by decide⟩

theorem source (x : Term) :
    NumericText.toNumber (ascii x.source) = some (number x) ∧
    NumberText.render (number x) = some x.code := by
  constructor
  · cases x <;> kernel_rfl
  · apply NumberText.Witness.rendered
    cases x <;> kernel_rfl

def value (x : Term) := Value.primitive (.number (number x))

def argument : Objects.Value → Option Text
  | .primitive (.number n) => NumberText.render n
  | _ => none

def select (compact : Bool) (x : Term) (slots : Intl.Slots) (i : ObjectId)
    (classify : Bool → Text → Category) (h : Heap Unit) :=
  Intl.enter slots Intl.Service.plural.name (.object i) [value x] h fun _ vs t =>
    (argument (vs.headD .undef)).bind
      (Intl.PluralDecimal.finish (settings compact) (classify compact) t)

def Observed (compact : Bool) (x : Term) (expected : Text) : Prop :=
  Computes compact x expected ∧
  (NumericText.toNumber (ascii x.source) = some (number x) ∧ NumberText.spelling (number x) = x.code) ∧
  ∀ slots i, slots i Intl.Service.plural.name = true →
    ∀ classify, Matches classify → ∀ h,
    ∃ c : Category, select compact x slots i classify h = some (.normal c,h) ∧ ascii c.name = expected

theorem observed (compact : Bool) (x : Term) : Observed compact x (label compact x) := by
  have mapped := source x
  have done := computes compact x
  refine ⟨done,⟨mapped.1,(NumberText.render_iff.mp mapped.2).1⟩,?_⟩
  intro slots i brand classify data h
  refine ⟨classify compact (output compact x).code,?_,done.2.2 classify data⟩
  rw [select,Intl.accepts brand]
  change (NumberText.render (number x)).bind _ = _
  rw [mapped.2]
  change Intl.PluralDecimal.finish _ _ _ _ = _
  rw [Intl.PluralDecimal.finish,Intl.PluralFrench.format]
  rfl

end JsProof.Test262.IntlPluralFrench
