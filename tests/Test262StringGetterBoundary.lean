import Test262StringGetter
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringGetter.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem split_operator : accepted "var exotic=0;var text=0;var fallback=0;var box={get [Symbol.toPrimitive](){exotic + = 1;return undefined;},get toString(){text += 1;return undefined;},get valueOf(){fallback += 1;return function(){return 'Y  ';};},};var answer=String.prototype.trimEnd.call(box)\nassert.sameValue(exotic,1);assert.sameValue(answer,'Y');assert.sameValue(text,1);assert.sameValue(fallback,1);" = false := by kernel_rfl

theorem comment_operator : accepted "var exotic=0;var text=0;var fallback=0;var box={get [Symbol.toPrimitive](){exotic +/*x*/= 1;return undefined;},get toString(){text += 1;return undefined;},get valueOf(){fallback += 1;return function(){return 'Y  ';};},};var answer=String.prototype.trimEnd.call(box)\nassert.sameValue(exotic,1);assert.sameValue(answer,'Y');assert.sameValue(text,1);assert.sameValue(fallback,1);" = false := by kernel_rfl

theorem wrong_operator : accepted "var exotic=0;var text=0;var fallback=0;var box={get [Symbol.toPrimitive](){exotic -= 1;return undefined;},get toString(){text += 1;return undefined;},get valueOf(){fallback += 1;return function(){return 'Y  ';};},};var answer=String.prototype.trimEnd.call(box)\nassert.sameValue(exotic,1);assert.sameValue(answer,'Y');assert.sameValue(text,1);assert.sameValue(fallback,1);" = false := by kernel_rfl

theorem duplicate : accepted "var exotic=0;var text=0;var fallback=0;var box={get [Symbol.toPrimitive](){exotic += 1;return undefined;},get toString(){text += 1;return undefined;},get toString(){fallback += 1;return function(){return 'Y  ';};},};var answer=String.prototype.trimEnd.call(box)\nassert.sameValue(exotic,1);assert.sameValue(answer,'Y');assert.sameValue(text,1);assert.sameValue(fallback,1);" = false := by kernel_rfl

theorem interposed : accepted "var exotic=0;var text=0;var fallback=0;var box={get [Symbol.toPrimitive](){exotic += 1;return undefined;},get toString(){text += 1;return undefined;},get valueOf(){fallback += 1;return function(){return 'Y  ';};},};var answer=String.prototype.trimEnd.call(box,1)\nassert.sameValue(exotic,1);assert.sameValue(answer,'Y');assert.sameValue(text,1);assert.sameValue(fallback,1);" = false := by kernel_rfl

theorem unknown : accepted "var exotic=0;var text=0;var fallback=0;var box={get [Symbol.toPrimitive](){exotic += 1;return undefined;},get toString(){absent += 1;return undefined;},get valueOf(){fallback += 1;return function(){return 'Y  ';};},};var answer=String.prototype.trimEnd.call(box)\nassert.sameValue(exotic,1);assert.sameValue(answer,'Y');assert.sameValue(text,1);assert.sameValue(fallback,1);" = false := by kernel_rfl

theorem unverified : accepted "var exotic=0;var text=0;var fallback=0;var box={get [Symbol.toPrimitive](){exotic += 1;return undefined;},get toString(){text += 1;return undefined;},get valueOf(){fallback += 1;return function(){return 'Y  ';};},};var answer=String.prototype.trimEnd.call(box)\nassert.sameValue(exotic,1);assert.sameValue(text,1);assert.sameValue(fallback,1);" = false := by kernel_rfl

theorem badreceiver : accepted "var exotic=0;var text=0;var fallback=0;var box={get [Symbol.toPrimitive](){exotic += 1;return undefined;},get toString(){text += 1;return undefined;},get valueOf(){fallback += 1;return function(){return 'Y  ';};},};var answer=String.prototype.trimEnd.call(text)\nassert.sameValue(exotic,1);assert.sameValue(answer,'Y');assert.sameValue(text,1);assert.sameValue(fallback,1);" = false := by kernel_rfl

theorem collision : accepted "var exotic=0;var text=0;var fallback=0;var box={get [Symbol.toPrimitive](){exotic += 1;return undefined;},get toString(){text += 1;return undefined;},get valueOf(){fallback += 1;return function(){return 'Y  ';};},};var exotic=String.prototype.trimEnd.call(box)\nassert.sameValue(exotic,1);assert.sameValue(answer,'Y');assert.sameValue(text,1);assert.sameValue(fallback,1);" = false := by kernel_rfl

theorem shadow : accepted "var String=0;var text=0;var fallback=0;var box={get [Symbol.toPrimitive](){exotic += 1;return undefined;},get toString(){text += 1;return undefined;},get valueOf(){fallback += 1;return function(){return 'Y  ';};},};var answer=String.prototype.trimEnd.call(box)\nassert.sameValue(exotic,1);assert.sameValue(answer,'Y');assert.sameValue(text,1);assert.sameValue(fallback,1);" = false := by kernel_rfl

theorem unreadtail : accepted "var exotic=0;var text=0;var fallback=0;var box={get [Symbol.toPrimitive](){exotic += 1;return undefined;},get toString(){text += 1;return undefined;},get valueOf(){fallback += 1;return function(){return 'Y  ';};},};var answer=String.prototype.trimEnd.call(box)\nassert.sameValue(exotic,1);assert.sameValue(answer,'Y');assert.sameValue(text,1);assert.sameValue(fallback,1); use(box);" = false := by kernel_rfl

theorem body : accepted "var exotic=0;var text=0;var fallback=0;var box={get [Symbol.toPrimitive](){exotic += 1;return undefined;},get toString(){text += 1;return undefined;},get valueOf(){fallback += 1;return function(){return this;};},};var answer=String.prototype.trimEnd.call(box)\nassert.sameValue(exotic,1);assert.sameValue(answer,'Y');assert.sameValue(text,1);assert.sameValue(fallback,1);" = false := by kernel_rfl

theorem operatorline : accepted "var exotic=0;var text=0;var fallback=0;var box={get [Symbol.toPrimitive](){exotic\n++;return undefined;},get toString(){text += 1;return undefined;},get valueOf(){fallback += 1;return function(){return 'Y  ';};},};var answer=String.prototype.trimEnd.call(box)\nassert.sameValue(exotic,1);assert.sameValue(answer,'Y');assert.sameValue(text,1);assert.sameValue(fallback,1);" = false := by kernel_rfl

theorem throwline : accepted "var box={get toString(){throw\nnew Test262Error();}};assert.throws(Test262Error,function(){String.prototype.trim.call(box);});" = false := by kernel_rfl

theorem key : accepted "var exotic=0;var text=0;var fallback=0;var box={get [Symbol.match](){exotic += 1;return undefined;},get toString(){text += 1;return undefined;},get valueOf(){fallback += 1;return function(){return 'Y  ';};},};var answer=String.prototype.trimEnd.call(box)\nassert.sameValue(exotic,1);assert.sameValue(answer,'Y');assert.sameValue(text,1);assert.sameValue(fallback,1);" = false := by kernel_rfl

end JsProof.Test262.StringGetter.Boundary

#print axioms JsProof.Test262.StringGetter.Boundary.split_operator
#print axioms JsProof.Test262.StringGetter.Boundary.comment_operator
#print axioms JsProof.Test262.StringGetter.Boundary.wrong_operator
#print axioms JsProof.Test262.StringGetter.Boundary.duplicate
#print axioms JsProof.Test262.StringGetter.Boundary.interposed
#print axioms JsProof.Test262.StringGetter.Boundary.unknown
#print axioms JsProof.Test262.StringGetter.Boundary.unverified
#print axioms JsProof.Test262.StringGetter.Boundary.badreceiver
#print axioms JsProof.Test262.StringGetter.Boundary.collision
#print axioms JsProof.Test262.StringGetter.Boundary.shadow
#print axioms JsProof.Test262.StringGetter.Boundary.unreadtail
#print axioms JsProof.Test262.StringGetter.Boundary.body
#print axioms JsProof.Test262.StringGetter.Boundary.operatorline
#print axioms JsProof.Test262.StringGetter.Boundary.throwline
#print axioms JsProof.Test262.StringGetter.Boundary.key
