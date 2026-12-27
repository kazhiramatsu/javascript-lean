import Test262StringNullReplace
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringNullReplace.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_symbol : accepted "var o={};o[Symbol.split]=null;o.toString=function(){return 'z';};o.valueOf=function(){throw new Test262Error('poison');};var f=function(){return '$&';};assert.sameValue('az'.replace(o,f),'a$&');" = false := by kernel_rfl

theorem excluded_wrong_this : accepted "var o={};o[Symbol.replace]=null;u.toString=function(){return 'z';};o.valueOf=function(){throw new Test262Error('poison');};var f=function(){return '$&';};assert.sameValue('az'.replace(o,f),'a$&');" = false := by kernel_rfl

theorem excluded_toString : accepted "var o={};o[Symbol.replace]=null;o.toString=function(){return\n'z';};o.valueOf=function(){throw new Test262Error('poison');};var f=function(){return '$&';};assert.sameValue('az'.replace(o,f),'a$&');" = false := by kernel_rfl

theorem excluded_throw : accepted "var o={};o[Symbol.replace]=null;o.toString=function(){return 'z';};o.valueOf=function(){throw\nnew Test262Error('poison');};var f=function(){return '$&';};assert.sameValue('az'.replace(o,f),'a$&');" = false := by kernel_rfl

theorem excluded_callback : accepted "var o={};o[Symbol.replace]=null;o.toString=function(){return 'z';};o.valueOf=function(){throw new Test262Error('poison');};var f=function(){return this;};assert.sameValue('az'.replace(o,f),'a$&');" = false := by kernel_rfl

theorem excluded_forward : accepted "var o={};o[Symbol.replace]=null;o.toString=function(){return 'z';};o.valueOf=function(){throw new Test262Error('poison');};var f=function(){return '$&';};assert.sameValue('az'.replace(o,g),'a$&');" = false := by kernel_rfl

theorem excluded_object : accepted "var o={};o[Symbol.replace]=null;o.toString=function(){return 'z';};o.valueOf=function(){throw new Test262Error('poison');};var f=function(){return '$&';};assert.sameValue('az'.replace(g,f),'a$&');" = false := by kernel_rfl

theorem excluded_shadow : accepted "var o={};o[Symbol.replace]=null;o.toString=function(){return 'z';};o.valueOf=function(){throw new Test262Error('poison');};var Symbol=function(){return '$&';};assert.sameValue('az'.replace(o,Symbol),'a$&');" = false := by kernel_rfl

theorem excluded_alias : accepted "var o={};o[Symbol.replace]=null;o.toString=function(){return 'z';};o.valueOf=function(){throw new Test262Error('poison');};var o=function(){return '$&';};assert.sameValue('az'.replace(o,o),'a$&');" = false := by kernel_rfl

theorem excluded_wrong_key : accepted "var o={};o[Symbol.replace]=null;o.toString=function(){return 'z';};o.onmessage=function(){throw new Test262Error('poison');};var f=function(){return '$&';};assert.sameValue('az'.replace(o,f),'a$&');" = false := by kernel_rfl

theorem excluded_trailing : accepted "var o={};o[Symbol.replace]=null;o.toString=function(){return 'z';};o.valueOf=function(){throw new Test262Error('poison');};var f=function(){return '$&';};assert.sameValue('az'.replace(o,f),'a$&');o.x=1;" = false := by kernel_rfl

theorem excluded_empty : accepted "var o={};o[Symbol.replace]=null;o.toString=function(){return 'q';};o.valueOf=function(){throw new Test262Error('poison');};var f=function(){return '';};" = false := by kernel_rfl

end JsProof.Test262.StringNullReplace.Boundary

#print axioms JsProof.Test262.StringNullReplace.Boundary.excluded_symbol
#print axioms JsProof.Test262.StringNullReplace.Boundary.excluded_wrong_this
#print axioms JsProof.Test262.StringNullReplace.Boundary.excluded_toString
#print axioms JsProof.Test262.StringNullReplace.Boundary.excluded_throw
#print axioms JsProof.Test262.StringNullReplace.Boundary.excluded_callback
#print axioms JsProof.Test262.StringNullReplace.Boundary.excluded_forward
#print axioms JsProof.Test262.StringNullReplace.Boundary.excluded_object
#print axioms JsProof.Test262.StringNullReplace.Boundary.excluded_shadow
#print axioms JsProof.Test262.StringNullReplace.Boundary.excluded_alias
#print axioms JsProof.Test262.StringNullReplace.Boundary.excluded_wrong_key
#print axioms JsProof.Test262.StringNullReplace.Boundary.excluded_trailing
#print axioms JsProof.Test262.StringNullReplace.Boundary.excluded_empty
