import Test262Reflexivity
import Test262IntlProperty

set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlProperty.Controls

def accepts (src : String) : Bool :=
  match lexAll src with
  | .ok tokens => (parse tokens).any check
  | .error _ => false

theorem range : accepts
    "verifyProperty(Intl.NumberFormat.prototype.formatRange, \"length\", {value: 2, writable: false, configurable: true, enumerable: false});" = true := by kernel_rfl

theorem wrongLength : accepts
    "verifyProperty(Intl.NumberFormat.prototype.formatRange, \"length\", {value: 1, writable: false, configurable: true, enumerable: false});" = false := by kernel_rfl

theorem badFlags : accepts
    "verifyProperty(Intl.DisplayNames, \"length\", {value: 2, writable: true, configurable: true, enumerable: false});" = false := by kernel_rfl

theorem wrongNamespace : accepts
    "verifyProperty(NumberFormat.prototype.formatRange, \"length\", {value: 2, writable: false, configurable: true, enumerable: false});" = false := by kernel_rfl

theorem optional : accepts
    "verifyProperty(Intl.DateTimeFormat, \"length\", {value: 0, writable: false, configurable: true, enumerable: false});" = true := by kernel_rfl

theorem missing : accepts
    "verifyProperty(Intl.NumberFormat.prototype.format, \"length\", {value: 1, writable: false, configurable: true, enumerable: false});" = false := by kernel_rfl

theorem toStringName : accepts
    "verifyProperty(Intl.Locale.prototype.toString, \"name\", {value: 'toString', writable: false, configurable: true, enumerable: false});" = true := by kernel_rfl

theorem mismatch : accepts
    "assert.sameValue(Intl.DisplayNames.length, 0); verifyProperty(Intl.Collator, \"length\", {value: 0, writable: false, configurable: true, enumerable: false});" = false := by kernel_rfl

theorem otherReceiver : accepts
    "assert.sameValue(Intl.ListFormat.length, 0); verifyProperty(Intl.Collator, \"length\", {value: 0, writable: false, configurable: true, enumerable: false});" = true := by kernel_rfl

theorem differentLengths : accepts
    "assert.sameValue(Intl.DisplayNames.length, 2); verifyProperty(Intl.Collator, \"length\", {value: 0, writable: false, configurable: true, enumerable: false});" = true := by kernel_rfl

theorem unlistedRead : accepts
    "assert.sameValue(Intl.Unknown.length, 0); verifyProperty(Intl.Collator, \"length\", {value: 0, writable: false, configurable: true, enumerable: false});" = false := by kernel_rfl

theorem wrongProbe : accepts
    "assert.sameValue(Intl.DisplayNames.length, 2); verifyProperty(Intl.Collator, \"length\", {value: 2, writable: false, configurable: true, enumerable: false});" = false := by kernel_rfl

theorem alias : accepts
    "assert.sameValue(typeof Intl.supportedValuesOf, \"function\"); verifyProperty(Intl, \"supportedValuesOf\", {writable:true, enumerable:false, configurable:true});" = true := by kernel_rfl

theorem newProperty : accepts
    "assert.sameValue(typeof Intl.make, \"function\"); verifyProperty(Intl, \"make\", {writable:true, enumerable:false, configurable:true});" = false := by kernel_rfl

end JsProof.Test262.IntlProperty.Controls

#print axioms JsProof.Test262.TemporalMetadata.verifiedFor
#print axioms JsProof.Test262.TemporalMetadata.parseWith
#print axioms JsProof.Test262.IntlAPI.constructors
#print axioms JsProof.Test262.IntlAPI.methods
#print axioms JsProof.Test262.IntlAPI.getters
#print axioms JsProof.Test262.IntlProperty.stable
#print axioms JsProof.Test262.IntlProperty.verified
#print axioms JsProof.Test262.IntlProperty.lexAll
#print axioms JsProof.Test262.IntlProperty.parse
#print axioms JsProof.Test262.IntlProperty.pass
#print axioms JsProof.Test262.IntlProperty.Controls.range
#print axioms JsProof.Test262.IntlProperty.Controls.wrongLength
#print axioms JsProof.Test262.IntlProperty.Controls.badFlags
#print axioms JsProof.Test262.IntlProperty.Controls.wrongNamespace
#print axioms JsProof.Test262.IntlProperty.Controls.optional
#print axioms JsProof.Test262.IntlProperty.Controls.missing
#print axioms JsProof.Test262.IntlProperty.Controls.toStringName
#print axioms JsProof.Test262.IntlProperty.observed
#print axioms JsProof.Test262.IntlProperty.Controls.mismatch
#print axioms JsProof.Test262.IntlProperty.Controls.otherReceiver
#print axioms JsProof.Test262.IntlProperty.Controls.differentLengths
#print axioms JsProof.Test262.IntlProperty.Controls.unlistedRead
#print axioms JsProof.Test262.IntlProperty.Controls.wrongProbe
#print axioms JsProof.Test262.IntlProperty.Controls.alias
#print axioms JsProof.Test262.IntlProperty.Controls.newProperty
