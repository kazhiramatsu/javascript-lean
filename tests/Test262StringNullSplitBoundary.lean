import Test262StringNullSplit
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringNullSplit.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_shadow : accepted "var Symbol={};Symbol[Symbol.split]=null;Symbol.toString=function(){return 'z';};Symbol.valueOf=function(){throw new Test262Error('poison');};assert.compareArray('azb'.split(Symbol),['a','b']);" = false := by kernel_rfl

theorem excluded_large : accepted "var o={};o[Symbol.split]=null;o.toString=function(){return 'z';};o.valueOf=function(){throw new Test262Error('poison');};assert.compareArray('azb'.split(o,9007199254740993),['a','b']);" = false := by kernel_rfl

theorem excluded_method : accepted "var o={};o[Symbol.search]=null;o.toString=function(){return 'z';};o.valueOf=function(){throw new Test262Error('poison');};assert.compareArray('azb'.split(o),['a','b']);" = false := by kernel_rfl

theorem excluded_callback : accepted "var o={};o[Symbol.split]=null;o.toString=function(){return v;};o.valueOf=function(){throw new Test262Error('poison');};assert.compareArray('azb'.split(o),['a','b']);" = false := by kernel_rfl

theorem excluded_obj : accepted "var o={};o[Symbol.split]=null;o.toString=function(){return 'z';};o.valueOf=function(){throw new Test262Error('poison');};assert.compareArray('azb'.split(obj),['a','b']);" = false := by kernel_rfl

theorem excluded_number : accepted "var o={};o[Symbol.split]=null;o.toString=function(){return 'z';};o.valueOf=function(){throw new Test262Error('poison');};assert.compareArray('azb'.split(o,n),['a','b']);" = false := by kernel_rfl

theorem excluded_sparse : accepted "var o={};o[Symbol.split]=null;o.toString=function(){return 'z';};o.valueOf=function(){throw new Test262Error('poison');};assert.compareArray('azb'.split(o),['a',,'b']);" = false := by kernel_rfl

theorem excluded_extra : accepted "var o={};o[Symbol.split]=null;o.toString=function(){return 'z';};o.valueOf=function(){throw new Test262Error('poison');};assert.compareArray('azb'.split(o),['a','b']);choose();" = false := by kernel_rfl

theorem excluded_no_actions : accepted "var o={};o[Symbol.split]=null;o.toString=function(){return 'z';};o.valueOf=function(){throw new Test262Error('poison');};" = false := by kernel_rfl

end JsProof.Test262.StringNullSplit.Boundary

#print axioms JsProof.Test262.StringNullSplit.Boundary.excluded_shadow
#print axioms JsProof.Test262.StringNullSplit.Boundary.excluded_large
#print axioms JsProof.Test262.StringNullSplit.Boundary.excluded_method
#print axioms JsProof.Test262.StringNullSplit.Boundary.excluded_callback
#print axioms JsProof.Test262.StringNullSplit.Boundary.excluded_obj
#print axioms JsProof.Test262.StringNullSplit.Boundary.excluded_number
#print axioms JsProof.Test262.StringNullSplit.Boundary.excluded_sparse
#print axioms JsProof.Test262.StringNullSplit.Boundary.excluded_extra
#print axioms JsProof.Test262.StringNullSplit.Boundary.excluded_no_actions
