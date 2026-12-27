import Test262StringNullReplace
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StringNullReplace.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem once_literal_dollar : checked r#"var o={};o[Symbol.replace]=null;o.toString=function(){return 'z';};o.valueOf=function(){throw new Test262Error('poison');};var f=function(){return '$&';};assert.sameValue('az'.replace(o,f),'a$&');"# = some true := by kernel_rfl

theorem once_template : checked r#"var o={};o[Symbol.replace]=null;o.toString=function(){return 'z';};o.valueOf=function(){throw new Test262Error('poison');};var f=function(){return 'x';};assert.sameValue('az'.replace(o,'$&'),'az');"# = some true := by kernel_rfl

theorem once_miss : checked r#"var o={};o[Symbol.replace]=null;o.toString=function(){return 'qq';};o.valueOf=function(){throw new Test262Error('poison');};var f=function(){return 'k';};assert.sameValue('u'.replace(o,f),'u');"# = some true := by kernel_rfl

theorem once_empty : checked r#"var o={};o[Symbol.replace]=null;o.toString=function(){return '';};o.valueOf=function(){throw new Test262Error('poison');};var f=function(){return 'X';};assert.sameValue('ab'.replace(o,f),'Xab');"# = some true := by kernel_rfl

theorem once_wrong_expansion : checked r#"var o={};o[Symbol.replace]=null;o.toString=function(){return 'z';};o.valueOf=function(){throw new Test262Error('poison');};var f=function(){return '$&';};assert.sameValue('az'.replace(o,f) ,'az');"# = some false := by kernel_rfl

theorem once_wrong_occurrence : checked r#"var o={};o[Symbol.replace]=null;o.toString=function(){return 'z';};o.valueOf=function(){throw new Test262Error('poison');};var f=function(){return 'X';};assert.sameValue('zz'.replace(o,f),'XX');"# = some false := by kernel_rfl

end JsProof.Test262.StringNullReplace.Controls

#print axioms JsProof.Test262.StringNullReplace.Controls.once_literal_dollar
#print axioms JsProof.Test262.StringNullReplace.Controls.once_template
#print axioms JsProof.Test262.StringNullReplace.Controls.once_miss
#print axioms JsProof.Test262.StringNullReplace.Controls.once_empty
#print axioms JsProof.Test262.StringNullReplace.Controls.once_wrong_expansion
#print axioms JsProof.Test262.StringNullReplace.Controls.once_wrong_occurrence
