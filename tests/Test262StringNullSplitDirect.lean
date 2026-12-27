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

theorem direct_normal : checked r#"var o={};o[Symbol.split]=null;o.toString=function(){return 'z';};o.valueOf=function(){throw new Test262Error('poison');};assert.compareArray('azb'.split(o),['a','b']);"# = some true := by kernel_rfl

theorem direct_boundary : checked r#"var o={};o[Symbol.split]=null;o.toString=function(){return 'z';};o.valueOf=function(){throw new Test262Error('poison');};assert.compareArray('zaz'.split(o),['','a','']);"# = some true := by kernel_rfl

theorem direct_units : checked r#"var o={};o[Symbol.split]=null;o.toString=function(){return '';};o.valueOf=function(){throw new Test262Error('poison');};assert.compareArray('ab'.split(o),['a','b']);"# = some true := by kernel_rfl

theorem direct_empty : checked r#"var o={};o[Symbol.split]=null;o.toString=function(){return '';};o.valueOf=function(){throw new Test262Error('poison');};assert.compareArray(''.split(o),[]);"# = some true := by kernel_rfl

theorem direct_overlap : checked r#"var o={};o[Symbol.split]=null;o.toString=function(){return 'zz';};o.valueOf=function(){throw new Test262Error('poison');};assert.compareArray('zzz'.split(o),['','z']);"# = some true := by kernel_rfl

theorem direct_wrong_unit : checked r#"var o={};o[Symbol.split]=null;o.toString=function(){return '';};o.valueOf=function(){throw new Test262Error('poison');};assert.compareArray('ab'.split(o),['ab']);"# = some false := by kernel_rfl

theorem direct_wrong_tail : checked r#"var o={};o[Symbol.split]=null;o.toString=function(){return 'z';};o.valueOf=function(){throw new Test262Error('poison');};assert.compareArray('z'.split(o),['']);"# = some false := by kernel_rfl

end JsProof.Test262.StringNullSplit.Controls

#print axioms JsProof.Test262.StringNullSplit.Controls.direct_normal
#print axioms JsProof.Test262.StringNullSplit.Controls.direct_boundary
#print axioms JsProof.Test262.StringNullSplit.Controls.direct_units
#print axioms JsProof.Test262.StringNullSplit.Controls.direct_empty
#print axioms JsProof.Test262.StringNullSplit.Controls.direct_overlap
#print axioms JsProof.Test262.StringNullSplit.Controls.direct_wrong_unit
#print axioms JsProof.Test262.StringNullSplit.Controls.direct_wrong_tail
