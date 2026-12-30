import Test262IntlPreferenceTypes
import ObjectIntlPreferenceCall
import Test262IntlLocaleRangeNumbers

/-!
Numeric option values, including the diagnostic argument interpolation.
Only an inherited toString, not the literal's own valueOf, is reached by
the string hint. The boolean route never looks up either method.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlPreference
open Values Objects


open Intl.Preference
open Intl.Options (ascii)
open IntlLocaleRange (half codec)

def Item.value : Item → Objects.Value
  | .no => flag false
  | .yes => flag true
  | .nil => .primitive .null
  | .zero => .primitive (.number (.ofNat 0))
  | .half => .primitive (.number IntlLocaleRange.half)
  | .trueText => str (ascii "true")
  | .falseText => str (ascii "false")
  | .hook => .object 3

def Item.message : Item → Text
  | .no | .falseText => ascii "false"
  | .yes | .trueText => ascii "true"
  | .nil => ascii "null"
  | .zero => ascii "0"
  | .half => ascii "0.5"
  | .hook => Intl.LocaleOptions.objectText

structure Coerced (x : Item) : Prop where
  present : x.value ≠ .undef
  boolean : numeric x.value = some (Properties.truthy x.value)
  spelled : ∀ c : Strings.Codec, c.asText (flag (Properties.truthy x.value)) =
    some (.normal (asWord (Properties.truthy x.value)))
  message : ∀ o, Strings.Coerced (Intl.LocaleOptions.ops codec) (Intl.LocaleOptions.home o)
      x.value .string codec.asText (.normal x.message,Intl.LocaleOptions.home o)

theorem messages (x : Item) : Intl.LocaleOptions.simple codec x.value =
    some (.normal x.message) := by
  cases x with
  | half | zero => kernel_rfl
  | _ => rfl

theorem coerced (x : Item) : Coerced x := by
  have ne := (Intl.LocaleOptions.decoded (messages x) {}).1
  exact ⟨ne,ite_eq_right ne,converted_bool _,fun o =>
    (Intl.LocaleOptions.decoded (messages x) o).2⟩

theorem valueOf_unused :
    Properties.truthy Item.hook.value = true ∧
    (∀ o, Intl.LocaleOptions.StringFirst o) ∧
    Item.hook.message = ascii "[object Object]" :=
  ⟨rfl,Intl.LocaleOptions.object_string,rfl⟩

end JsProof.Test262.IntlPreference
