import Test262Reflexivity
import Test262IntlParent

set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlParent.Controls

def accepts (src : String) : Bool :=
  match lexAll src with
  | .ok tokens => (parse tokens).any check
  | .error _ => false

theorem member : accepts
    "assert(Object.isExtensible(Intl.ListFormat.prototype));assert.sameValue(Object.getPrototypeOf(Intl.ListFormat.prototype),Object.prototype);" = true := by kernel_rfl

theorem namespaceObject : accepts
    "assert(Object.isExtensible(Intl));assert.sameValue(Object.getPrototypeOf(Intl),Object.prototype);assert.sameValue(this.Intl,Intl);" = true := by kernel_rfl

theorem notClass : accepts
    "assert(Object.isExtensible(Intl.Missing.prototype));assert.sameValue(Object.getPrototypeOf(Intl.Missing.prototype),Object.prototype);" = false := by kernel_rfl

theorem wrongParent : accepts
    "assert(Object.isExtensible(Intl.ListFormat.prototype));assert.sameValue(Object.getPrototypeOf(Intl.ListFormat.prototype),Function.prototype);" = false := by kernel_rfl

theorem wrongReceiver : accepts
    "assert(Object.isExtensible(Intl));assert.sameValue(Object.getPrototypeOf(Intl),Object.prototype);assert.sameValue(this.Object,Intl);" = false := by kernel_rfl

theorem mixed : accepts
    "assert(Object.isExtensible(Intl.DurationFormat.prototype));assert.sameValue(Object.getPrototypeOf(Intl.ListFormat.prototype),Object.prototype);" = false := by kernel_rfl

end JsProof.Test262.IntlParent.Controls

#print axioms JsProof.Test262.IntlParent.observed
#print axioms JsProof.Test262.IntlParent.live
#print axioms JsProof.Test262.IntlParent.verified
#print axioms JsProof.Test262.IntlParent.pass
#print axioms JsProof.Test262.IntlParent.Controls.member
#print axioms JsProof.Test262.IntlParent.Controls.namespaceObject
#print axioms JsProof.Test262.IntlParent.Controls.notClass
#print axioms JsProof.Test262.IntlParent.Controls.wrongParent
#print axioms JsProof.Test262.IntlParent.Controls.wrongReceiver
#print axioms JsProof.Test262.IntlParent.Controls.mixed
