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

theorem all_literal : checked r#"var o={};o[Symbol.replace]=null;o.toString=function(){return 'z';};o.valueOf=function(){throw new Test262Error('poison');};var f=function(){return '$&';};assert.sameValue('zz'.replaceAll(o,f),'$&$&');"# = some true := by kernel_rfl

theorem all_chain : checked r#"var o={};o[Symbol.replace]=null;o.toString=function(){return 'z';};o.valueOf=function(){throw new Test262Error('poison');};var f=function(){return '$&';};assert.sameValue('zz'.replaceAll(o,f),'$&$&');assert.sameValue('zz'.replace(o,f),'$&z');assert.sameValue('az'.replace(o,'$&'),'az');"# = some true := by kernel_rfl

theorem all_nonoverlap : checked r#"var o={};o[Symbol.replace]=null;o.toString=function(){return 'qq';};o.valueOf=function(){throw new Test262Error('poison');};var f=function(){return 'j';};assert.sameValue('qqq'.replaceAll(o,f),'jq');"# = some true := by kernel_rfl

theorem all_empty : checked r#"var o={};o[Symbol.replace]=null;o.toString=function(){return '';};o.valueOf=function(){throw new Test262Error('poison');};var f=function(){return '0';};assert.sameValue('aa'.replaceAll(o,f),'0a0a0');"# = some true := by kernel_rfl

theorem all_missed_last : checked r#"var o={};o[Symbol.replace]=null;o.toString=function(){return 'q';};o.valueOf=function(){throw new Test262Error('poison');};var f=function(){return 'u';};assert.sameValue('qq'.replaceAll(o,f),'uq');"# = some false := by kernel_rfl

theorem all_template_failure : checked r#"var o={};o[Symbol.replace]=null;o.toString=function(){return 'q';};o.valueOf=function(){throw new Test262Error('poison');};var f=function(){return 'Y';};assert.sameValue('q'.replaceAll(o,'$&'),'Y');"# = some false := by kernel_rfl

end JsProof.Test262.StringNullReplace.Controls

#print axioms JsProof.Test262.StringNullReplace.Controls.all_literal
#print axioms JsProof.Test262.StringNullReplace.Controls.all_chain
#print axioms JsProof.Test262.StringNullReplace.Controls.all_nonoverlap
#print axioms JsProof.Test262.StringNullReplace.Controls.all_empty
#print axioms JsProof.Test262.StringNullReplace.Controls.all_missed_last
#print axioms JsProof.Test262.StringNullReplace.Controls.all_template_failure
