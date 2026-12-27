import Test262StringNullSplit
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StringNullSplit.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem limit_zero : checked r#"var o={};o[Symbol.split]=null;o.toString=function(){return 'x';};o.valueOf=function(){throw new Test262Error('poison');};assert.compareArray('x'.split(o,0),[]);"# = some true := by kernel_rfl

theorem limit_modulo : checked r#"var o={};o[Symbol.split]=null;o.toString=function(){return 'x';};o.valueOf=function(){throw new Test262Error('poison');};assert.compareArray('ax'.split(o,4294967297),['a']);"# = some true := by kernel_rfl

theorem limit_order : checked r#"var o={};o[Symbol.split]=null;o.toString=function(){return '_';};o.valueOf=function(){throw new Test262Error('poison');};assert.compareArray('a_b_c'.split(o,1),['a']);assert.compareArray('_'.split(o,2),['','']);"# = some true := by kernel_rfl

theorem limit_wrong : checked r#"var o={};o[Symbol.split]=null;o.toString=function(){return '_';};o.valueOf=function(){throw new Test262Error('poison');};assert.compareArray('a_b'.split(o,1),['a','b']);"# = some false := by kernel_rfl

theorem limit_wrong_second : checked r#"var o={};o[Symbol.split]=null;o.toString=function(){return 'x';};o.valueOf=function(){throw new Test262Error('poison');};assert.compareArray('ax'.split(o,1),['a']);assert.compareArray('xx'.split(o,2),['','x']);"# = some false := by kernel_rfl

end JsProof.Test262.StringNullSplit.Controls

#print axioms JsProof.Test262.StringNullSplit.Controls.limit_zero
#print axioms JsProof.Test262.StringNullSplit.Controls.limit_modulo
#print axioms JsProof.Test262.StringNullSplit.Controls.limit_order
#print axioms JsProof.Test262.StringNullSplit.Controls.limit_wrong
#print axioms JsProof.Test262.StringNullSplit.Controls.limit_wrong_second
