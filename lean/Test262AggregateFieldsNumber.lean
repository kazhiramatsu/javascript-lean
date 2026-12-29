import Test262AggregateFieldsArgument
import Test262NumberText
import Test262Reflexivity

/-!
The single numeric message in this grammar has a unique two-digit decimal spelling. Check its binary64 formatting and parsing with the shared codec.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AggregateFields
open JsProof.Values JsProof.Objects
open GlobalVisibility (ascii varKey)
open Objects.Conversion (toStringKey)
open Objects.ErrorText (messageKey nameKey)
open ErrorRender (text noGetters)
open ErrorCause (hidden causeKey errorsKey Extension Changed)
open ErrorIdentity (Target place seed Ready)


theorem numeric : NumberText.render (.ofNat 42) = Message.number.render ∧
    NumericText.toNumber (ascii "42") = some (.ofNat 42) :=
  ⟨by kernel_rfl,by kernel_rfl⟩

theorem codec_number {n : Number} {s : Text} (defined : number n = some s) :
    NumberText.render n = some s ∧ NumericText.toNumber s = some n := by
  unfold number at defined
  split at defined
  next yes => cases yes;cases defined;exact numeric
  next no => cases defined

end JsProof.Test262.AggregateFields
