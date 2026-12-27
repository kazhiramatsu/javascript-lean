import Test262StringNullMatch
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringNullMatch.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_symbol : accepted "var o={};o[Symbol.replace]=null;o.toString=function(){return '\\\\d';};o.valueOf=function(){throw new Test262Error('poison');};assert.sameValue('q48'.match(o)[0],'4');" = false := by kernel_rfl

theorem excluded_kind : accepted "var o={};o[Symbol.match]=null;o.toString=function(){return '\\\\d';};o.valueOf=function(){throw new Test262Error('poison');};assert.sameValue('q48'.search(o)[0],'4');" = false := by kernel_rfl

theorem excluded_args : accepted "var o={};o[Symbol.match]=null;o.toString=function(){return '\\\\d';};o.valueOf=function(){throw new Test262Error('poison');};assert.sameValue('q48'.match(k)[0],'4');" = false := by kernel_rfl

theorem excluded_subscript : accepted "var o={};o[Symbol.match]=null;o.toString=function(){return '\\\\d';};o.valueOf=function(){throw new Test262Error('poison');};assert.sameValue('q48'.match(o)[1],'4');" = false := by kernel_rfl

theorem excluded_no_match_property : accepted "var o={};o[Symbol.match]=null;o.toString=function(){return '\\\\d';};o.valueOf=function(){throw new Test262Error('poison');};assert.sameValue('q48'.match(o),'4');" = false := by kernel_rfl

theorem excluded_result : accepted "var o={};o[Symbol.search]=null;o.toString=function(){return '\\\\d';};o.valueOf=function(){throw new Test262Error('poison');};assert.sameValue('r'.search(o),null);assert.sameValue('r48'.search(o),1);" = false := by kernel_rfl

theorem excluded_backref : accepted "var o={};o[Symbol.match]=null;o.toString=function(){return '(a)';};o.valueOf=function(){throw new Test262Error('poison');};assert.sameValue('a'.match(o)[0],'a');" = false := by kernel_rfl

theorem excluded_quantifier : accepted "var o={};o[Symbol.search]=null;o.toString=function(){return 'a*';};o.valueOf=function(){throw new Test262Error('poison');};assert.sameValue('abc'.search(o),0);" = false := by kernel_rfl

theorem excluded_shadow : accepted "var Test262Error={};Test262Error[Symbol.search]=null;Test262Error.toString=function(){return '\\\\d';};Test262Error.valueOf=function(){throw new Test262Error('poison');};assert.sameValue('r'.search(Test262Error),-1);assert.sameValue('r48'.search(Test262Error),1);" = false := by kernel_rfl

theorem excluded_trailing : accepted "var o={};o[Symbol.search]=null;o.toString=function(){return '\\\\d';};o.valueOf=function(){throw new Test262Error('poison');};assert.sameValue('r'.search(o),-1);assert.sameValue('r48'.search(o),1);abort();" = false := by kernel_rfl

theorem excluded_no_checks : accepted "var o={};o[Symbol.search]=null;o.toString=function(){return 'a';};o.valueOf=function(){throw new Test262Error('poison');};" = false := by kernel_rfl

end JsProof.Test262.StringNullMatch.Boundary

#print axioms JsProof.Test262.StringNullMatch.Boundary.excluded_symbol
#print axioms JsProof.Test262.StringNullMatch.Boundary.excluded_kind
#print axioms JsProof.Test262.StringNullMatch.Boundary.excluded_args
#print axioms JsProof.Test262.StringNullMatch.Boundary.excluded_subscript
#print axioms JsProof.Test262.StringNullMatch.Boundary.excluded_no_match_property
#print axioms JsProof.Test262.StringNullMatch.Boundary.excluded_result
#print axioms JsProof.Test262.StringNullMatch.Boundary.excluded_backref
#print axioms JsProof.Test262.StringNullMatch.Boundary.excluded_quantifier
#print axioms JsProof.Test262.StringNullMatch.Boundary.excluded_shadow
#print axioms JsProof.Test262.StringNullMatch.Boundary.excluded_trailing
#print axioms JsProof.Test262.StringNullMatch.Boundary.excluded_no_checks
