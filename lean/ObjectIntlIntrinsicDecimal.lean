import Test262Decimal
import ObjectIntlIntrinsicTarget
import ObjectIntlGroupingRender
import Test262NumberText
import Test262Reflexivity

/-!
Two concrete US/English decimal requests. Inputs are the exact BigInt 12345 and the binary64 literal 1.23 through Number::toString. Decode default digit and grouping choices before the common rounding and punctuation algorithms.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Intrinsic
open Values (Text Number)
open Grouping (Setting Place layout)
open Options (ascii)

set_option exponentiation.threshold 4096
set_option maxHeartbeats 1600000

def hundredths := (Test262.Decimal.ofRatio false 123 100).getD .nan
def small : Round.Decimal := ⟨false,123,2⟩
def large : Round.Decimal := ⟨false,12345,0⟩

theorem decimalLiteral :
    Test262.Decimal.ofRatio false 123 100 = some hundredths ∧
    Test262.NumberText.render hundredths = some (ascii "1.23") ∧
    Round.Exact (ascii "1.23") small :=
  ⟨by kernel_rfl,by kernel_rfl,Round.parsed (by kernel_rfl)⟩

def render (x : Setting) (v : Round.Decimal) : Option Text := do
  let r ← Exponent.calculate (Place.american.scale x) x.slots v
  guard (r.raw.layout 1 false).wellFormed
  return (layout .american x r).flatMap Prod.snd

structure Formatted (v : Round.Decimal) (output : Text) : Prop where
  options : Grouping.Setup .omitted
  grouped : ∃ r, Exponent.Scaled (Place.american.scale .omitted) Setting.omitted.slots v r ∧
    (r.raw.layout 1 false).WellFormed ∧
    (GroupDigits.groups Setting.omitted.mode 3 (r.raw.layout 1 false).whole).flatten =
      (r.raw.layout 1 false).whole ∧
    (layout .american .omitted r).flatMap Prod.snd = output

theorem formatted {v output} (ok : render .omitted v = some output) : Formatted v output := by
  obtain ⟨r,calculation,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨u,present,eq⟩ := Assign.bind_some_iff.mp rest
  cases eq
  refine ⟨Grouping.setup _,r,Exponent.calculated calculation,?_,
    GroupDigits.digitOrder (by decide) _ _,rfl⟩
  apply Round.Body.sound
  unfold guard at present
  split at present
  · assumption
  · cases present

theorem fraction : Formatted small (ascii "1.23") := formatted (by kernel_rfl)
theorem grouped : Formatted large (ascii "12,345") := formatted (by kernel_rfl)
theorem ungrouped : render .disabled large = some (ascii "12345") := by kernel_rfl

end JsProof.Objects.Intl.Intrinsic
