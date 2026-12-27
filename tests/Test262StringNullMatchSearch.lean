import Test262StringNullMatch
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StringNullMatch.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem search_repeat : checked r#"var o={};o[Symbol.search]=null;o.toString=function(){return '\\d';};o.valueOf=function(){throw new Test262Error('poison');};assert.sameValue('r'.search(o),-1);assert.sameValue('r48'.search(o),1);"# = some true := by kernel_rfl

theorem search_zero : checked r#"var o={};o[Symbol.search]=null;o.toString=function(){return '[a-z]';};o.valueOf=function(){throw new Test262Error('poison');};assert.sameValue('abb'.search(o),0);"# = some true := by kernel_rfl

theorem search_maximal : checked r#"var o={};o[Symbol.search]=null;o.toString=function(){return 'r+';};o.valueOf=function(){throw new Test262Error('poison');};assert.sameValue('trr r'.search(o),1);"# = some true := by kernel_rfl

theorem search_empty : checked r#"var o={};o[Symbol.search]=null;o.toString=function(){return '';};o.valueOf=function(){throw new Test262Error('poison');};assert.sameValue(''.search(o),0);assert.sameValue('abc'.search(o),0);"# = some true := by kernel_rfl

theorem search_wrong_later : checked r#"var o={};o[Symbol.search]=null;o.toString=function(){return 't';};o.valueOf=function(){throw new Test262Error('poison');};assert.sameValue('tt'.search(o),1);"# = some false := by kernel_rfl

theorem search_wrong_sign : checked r#"var o={};o[Symbol.search]=null;o.toString=function(){return 'a';};o.valueOf=function(){throw new Test262Error('poison');};assert.sameValue('a'.search(o),-0);"# = some false := by kernel_rfl

theorem search_wrong_miss : checked r#"var o={};o[Symbol.search]=null;o.toString=function(){return 'x';};o.valueOf=function(){throw new Test262Error('poison');};assert.sameValue('xx'.search(o),-1);"# = some false := by kernel_rfl

end JsProof.Test262.StringNullMatch.Controls

#print axioms JsProof.Test262.StringNullMatch.Controls.search_repeat
#print axioms JsProof.Test262.StringNullMatch.Controls.search_zero
#print axioms JsProof.Test262.StringNullMatch.Controls.search_maximal
#print axioms JsProof.Test262.StringNullMatch.Controls.search_empty
#print axioms JsProof.Test262.StringNullMatch.Controls.search_wrong_later
#print axioms JsProof.Test262.StringNullMatch.Controls.search_wrong_sign
#print axioms JsProof.Test262.StringNullMatch.Controls.search_wrong_miss
