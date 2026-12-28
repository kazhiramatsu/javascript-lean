import Test262Reflexivity
import Test262IntlBound

set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlBound.Controls

def accepts (src : String) : Bool :=
  match lexAll src with
  | .ok tokens => (parse tokens).any check
  | .error _ => false

theorem byDescriptor : accepts
    "var compareFn = Object.getOwnPropertyDescriptor(Intl.Collator.prototype, \"compare\").get; assert.sameValue(Object.prototype.toString.call(compareFn), \"[object Function]\"); assert(Object.isExtensible(compareFn)); assert.sameValue(Object.getPrototypeOf(compareFn), Function.prototype); assert.sameValue(compareFn.hasOwnProperty(\"prototype\"), false); assert.sameValue(isConstructor(compareFn), false);" = true := by kernel_rfl

theorem byInstance : accepts
    "var formatFn = new Intl.DateTimeFormat().format; assert.sameValue(Object.prototype.toString.call(formatFn), \"[object Function]\"); assert(Object.isExtensible(formatFn)); assert.sameValue(Object.getPrototypeOf(formatFn), Function.prototype); assert.sameValue(formatFn.hasOwnProperty(\"prototype\"), false); assert.sameValue(isConstructor(formatFn), false);" = true := by kernel_rfl

theorem byNumber : accepts
    "var formatFn = new Intl.NumberFormat().format; assert.sameValue(Object.prototype.toString.call(formatFn), \"[object Function]\"); assert(Object.isExtensible(formatFn)); assert.sameValue(Object.getPrototypeOf(formatFn), Function.prototype); assert.sameValue(formatFn.hasOwnProperty(\"prototype\"), false); assert.sameValue(isConstructor(formatFn), false);" = true := by kernel_rfl

theorem receiver : accepts
    "var formatFn = new Intl.DateTimeFormat().compare; assert.sameValue(Object.prototype.toString.call(formatFn), \"[object Function]\"); assert(Object.isExtensible(formatFn)); assert.sameValue(Object.getPrototypeOf(formatFn), Function.prototype); assert.sameValue(formatFn.hasOwnProperty(\"prototype\"), false); assert.sameValue(isConstructor(formatFn), false);" = false := by kernel_rfl

theorem missingCall : accepts
    "var formatFn = new Intl.DateTimeFormat.format; assert.sameValue(Object.prototype.toString.call(formatFn), \"[object Function]\"); assert(Object.isExtensible(formatFn)); assert.sameValue(Object.getPrototypeOf(formatFn), Function.prototype); assert.sameValue(formatFn.hasOwnProperty(\"prototype\"), false); assert.sameValue(isConstructor(formatFn), false);" = false := by kernel_rfl

theorem valueSlot : accepts
    "var compareFn = Object.getOwnPropertyDescriptor(Intl.Collator.prototype, \"compare\").value; assert.sameValue(Object.prototype.toString.call(compareFn), \"[object Function]\"); assert(Object.isExtensible(compareFn)); assert.sameValue(Object.getPrototypeOf(compareFn), Function.prototype); assert.sameValue(compareFn.hasOwnProperty(\"prototype\"), false); assert.sameValue(isConstructor(compareFn), false);" = false := by kernel_rfl

theorem alias : accepts
    "var compareFn = Object.getOwnPropertyDescriptor(Intl.Collator.prototype, \"compare\").get; assert.sameValue(Object.prototype.toString.call(compareFn), \"[object Function]\"); assert(Object.isExtensible(compareFn)); assert.sameValue(Object.getPrototypeOf(compareFn), Function.prototype); assert.sameValue(compareFn.hasOwnProperty(\"prototype\"), false); assert.sameValue(isConstructor(Object), false);" = false := by kernel_rfl

theorem tag : accepts
    "var formatFn = new Intl.DateTimeFormat().format; assert.sameValue(Object.prototype.toString.call(formatFn), \"[object Object]\"); assert(Object.isExtensible(formatFn)); assert.sameValue(Object.getPrototypeOf(formatFn), Function.prototype); assert.sameValue(formatFn.hasOwnProperty(\"prototype\"), false); assert.sameValue(isConstructor(formatFn), false);" = false := by kernel_rfl

theorem constructible : accepts
    "var formatFn = new Intl.DateTimeFormat().format; assert.sameValue(Object.prototype.toString.call(formatFn), \"[object Function]\"); assert(Object.isExtensible(formatFn)); assert.sameValue(Object.getPrototypeOf(formatFn), Function.prototype); assert.sameValue(formatFn.hasOwnProperty(\"prototype\"), true); assert.sameValue(isConstructor(formatFn), false);" = false := by kernel_rfl

theorem constructorProbe : accepts
    "var formatFn = new Intl.DateTimeFormat().format; assert.sameValue(Object.prototype.toString.call(formatFn), \"[object Function]\"); assert(Object.isExtensible(formatFn)); assert.sameValue(Object.getPrototypeOf(formatFn), Function.prototype); assert.sameValue(formatFn.hasOwnProperty(\"prototype\"), false); assert.sameValue(isConstructor(formatFn), true);" = false := by kernel_rfl

theorem tail : accepts
    "var formatFn = new Intl.DateTimeFormat().format; assert.sameValue(Object.prototype.toString.call(formatFn), \"[object Function]\"); assert(Object.isExtensible(formatFn)); assert.sameValue(Object.getPrototypeOf(formatFn), Function.prototype); assert.sameValue(formatFn.hasOwnProperty(\"prototype\"), false); assert.sameValue(isConstructor(formatFn), false); new formatFn();" = false := by kernel_rfl

theorem extraArgument : accepts
    "var formatFn = new Intl.DateTimeFormat(3).format; assert.sameValue(Object.prototype.toString.call(formatFn), \"[object Function]\"); assert(Object.isExtensible(formatFn)); assert.sameValue(Object.getPrototypeOf(formatFn), Function.prototype); assert.sameValue(formatFn.hasOwnProperty(\"prototype\"), false); assert.sameValue(isConstructor(formatFn), false);" = false := by kernel_rfl

end JsProof.Test262.IntlBound.Controls

#print axioms JsProof.Objects.Intl.Bound.created
#print axioms JsProof.Objects.Intl.Bound.remembered
#print axioms JsProof.Objects.Intl.Bound.repeated
#print axioms JsProof.Objects.Intl.Bound.primitive
#print axioms JsProof.Objects.Intl.Bound.incompatible
#print axioms JsProof.Test262.IntlBound.pass
#print axioms JsProof.Test262.IntlBound.verified
#print axioms JsProof.Test262.IntlBound.tag_read
#print axioms JsProof.Test262.IntlBound.inspected
#print axioms JsProof.Test262.IntlBound.obtained
#print axioms JsProof.Test262.IntlBound.stored
#print axioms JsProof.Test262.IntlBound.resolved
#print axioms JsProof.Test262.IntlBound.Controls.byDescriptor
#print axioms JsProof.Test262.IntlBound.Controls.byInstance
#print axioms JsProof.Test262.IntlBound.Controls.byNumber
#print axioms JsProof.Test262.IntlBound.Controls.receiver
#print axioms JsProof.Test262.IntlBound.Controls.missingCall
#print axioms JsProof.Test262.IntlBound.Controls.valueSlot
#print axioms JsProof.Test262.IntlBound.Controls.alias
#print axioms JsProof.Test262.IntlBound.Controls.tag
#print axioms JsProof.Test262.IntlBound.Controls.constructible
#print axioms JsProof.Test262.IntlBound.Controls.constructorProbe
#print axioms JsProof.Test262.IntlBound.Controls.tail
#print axioms JsProof.Test262.IntlBound.Controls.extraArgument
