import Test262Reflexivity
import Test262IntlSurface

set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlSurface.Controls

def accepts (src : String) : Bool :=
  match lexAll src with
  | .ok tokens => (parse tokens).any check
  | .error _ => false

theorem backLink : accepts
    "verifyProperty(Intl.Collator.prototype, \"constructor\", { value: Intl.Collator, writable: true, enumerable: false, configurable: true });" = true := by kernel_rfl

theorem withoutValue : accepts
    "verifyProperty(Intl.Collator.prototype, \"constructor\", { writable: true, enumerable: false, configurable: true });" = true := by kernel_rfl

theorem crossedLink : accepts
    "verifyProperty(Intl.Collator.prototype, \"constructor\", { value: Intl.Locale, writable: true, enumerable: false, configurable: true });" = false := by kernel_rfl

theorem typeCheck : accepts
    "assert.sameValue(typeof Intl.Segmenter, \"function\"); verifyProperty(Intl, \"Segmenter\", { value: Intl.Segmenter, writable: true, enumerable: false, configurable: true });" = true := by kernel_rfl

theorem wrongType : accepts
    "assert.sameValue(typeof Intl.Segmenter, \"object\"); verifyProperty(Intl, \"Segmenter\", { value: Intl.Segmenter, writable: true, enumerable: false, configurable: true });" = false := by kernel_rfl

theorem unrelatedKey : accepts
    "assert.sameValue(typeof Intl.Segmenter, \"function\"); verifyProperty(Intl, \"Collator\", { value: Intl.Segmenter, writable: true, enumerable: false, configurable: true });" = false := by kernel_rfl

theorem unknownFamily : accepts
    "verifyProperty(Intl.Object.prototype, \"constructor\", { value: Intl.Object, writable: true, enumerable: false, configurable: true });" = false := by kernel_rfl

theorem tagValue : accepts
    "verifyProperty(Intl.Locale.prototype, Symbol.toStringTag, { value: \"Intl.Locale\", writable: false, enumerable: false, configurable: true });" = true := by kernel_rfl

theorem wrongName : accepts
    "verifyProperty(Intl.Locale.prototype, Symbol.toStringTag, { value: \"Locale\", writable: false, enumerable: false, configurable: true });" = false := by kernel_rfl

theorem symbolIdentity : accepts
    "verifyProperty(Intl.Locale.prototype, \"Symbol.toStringTag\", { value: \"Intl.Locale\", writable: false, enumerable: false, configurable: true });" = false := by kernel_rfl

theorem frozenPrototype : accepts
    "verifyProperty(Intl.NumberFormat, \"prototype\", { writable: false, enumerable: false, configurable: false });" = true := by kernel_rfl

theorem unlocked : accepts
    "verifyProperty(Intl.NumberFormat, \"prototype\", { writable: false, enumerable: false, configurable: true });" = false := by kernel_rfl

theorem duplicate : accepts
    "verifyProperty(Intl.NumberFormat, \"prototype\", { writable: false, writable: false, enumerable: false, configurable: false });" = false := by kernel_rfl

theorem residue : accepts
    "verifyProperty(Intl.NumberFormat, \"prototype\", { writable: false, enumerable: false, configurable: false }); x();" = false := by kernel_rfl

end JsProof.Test262.IntlSurface.Controls

#print axioms JsProof.Test262.IntlSurface.registered
#print axioms JsProof.Test262.IntlSurface.different
#print axioms JsProof.Test262.IntlSurface.expected
#print axioms JsProof.Test262.IntlSurface.matches_check
#print axioms JsProof.Test262.IntlSurface.assertions
#print axioms JsProof.Test262.IntlSurface.verified
#print axioms JsProof.Test262.IntlSurface.realized
#print axioms JsProof.Test262.IntlSurface.lexAll
#print axioms JsProof.Test262.IntlSurface.parse
#print axioms JsProof.Test262.IntlSurface.pass
#print axioms JsProof.Test262.DataProbe.registered
#print axioms JsProof.Test262.DataProbe.executes
#print axioms JsProof.Test262.IntlSurface.Controls.backLink
#print axioms JsProof.Test262.IntlSurface.Controls.withoutValue
#print axioms JsProof.Test262.IntlSurface.Controls.crossedLink
#print axioms JsProof.Test262.IntlSurface.Controls.typeCheck
#print axioms JsProof.Test262.IntlSurface.Controls.wrongType
#print axioms JsProof.Test262.IntlSurface.Controls.unrelatedKey
#print axioms JsProof.Test262.IntlSurface.Controls.unknownFamily
#print axioms JsProof.Test262.IntlSurface.Controls.tagValue
#print axioms JsProof.Test262.IntlSurface.Controls.wrongName
#print axioms JsProof.Test262.IntlSurface.Controls.symbolIdentity
#print axioms JsProof.Test262.IntlSurface.Controls.frozenPrototype
#print axioms JsProof.Test262.IntlSurface.Controls.unlocked
#print axioms JsProof.Test262.IntlSurface.Controls.duplicate
#print axioms JsProof.Test262.IntlSurface.Controls.residue
