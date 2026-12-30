import ObjectIntlGroupingOptionsValue
import Test262IntlRelativeCoerce
import Test262NumberTextWitness

/-!
Apply the shared object-to-string operation to the empty object, and the
checked shortest binary64 rendering to 42. Identity on primitive strings
is valid within the admitted UTF-16 bound.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlGroupingOptions
open Values Objects


open Intl.GroupingOptions
open Intl.Options (ascii)
open Intl.Relative (UnitText heap)
open IntlRelative (operations)
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1200000

def valid : Input → Bool
  | .string s => Strings.allowed s
  | _ => true

def Converted (x : Input) := x.needsText →
  UnitText operations heap x.value (.normal x.spelling,heap)

theorem primitive {n s}
    (rendered : NumberText.render n = some s) (allowed : Strings.allowed s = true) :
    UnitText operations heap (.primitive (.number n)) (.normal s,heap) := by
  apply IntlRelative.rendered (u:=.datum (.number n))
  have actual : IntlLocaleRange.codec.asText (.primitive (.number n)) =
      some (.normal s) := by
    rw [Strings.Codec.asText,Strings.Codec.render]
    have num : IntlLocaleRange.codec.number n = some s := rendered
    rw [num]
    change (if Strings.allowed s then some (Completion.normal s) else none) = _
    rw [allowed];rfl
  rw [IntlRelative.toText,actual];rfl

theorem numeral :
    NumericText.toNumber (ascii "42") = some (.ofNat 42) ∧ Converted .amount := by
  have good := NumberText.Witness.rendered
    (show NumberText.Witness.accepts (.ofNat 42) (ascii "42") = true from by kernel_rfl)
  refine ⟨(NumberText.render_iff.mp good).2,fun _ => ?_⟩
  exact primitive good rfl

theorem converted {x : Input} (ok : valid x = true) : Converted x := by
  intro needed
  cases x with
  | omitted | undef => exact False.elim (needed.1 rfl)
  | flag b =>
    cases b
    · exact nomatch (show false = true from needed.2.2)
    · exact False.elim (needed.2.1 rfl)
  | null | zero => exact nomatch (show false = true from needed.2.2)
  | amount => exact numeral.2 needed
  | empty => exact IntlRelative.rendered (u:=.literal .empty) (by rfl)
  | string s =>
    apply IntlRelative.rendered (u:=.datum (.text s))
    have actual : IntlLocaleRange.codec.asText (.primitive (.text s)) = some (.normal s) := by
      change (if Strings.allowed s then some (Completion.normal s) else none) = _
      rw [show Strings.allowed s = true from ok];rfl
    rw [IntlRelative.toText,actual];rfl

end JsProof.Test262.IntlGroupingOptions
