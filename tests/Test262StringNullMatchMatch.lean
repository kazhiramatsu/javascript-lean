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

theorem match_digit : checked r#"var o={};o[Symbol.match]=null;o.toString=function(){return '\\d';};o.valueOf=function(){throw new Test262Error('poison');};assert.sameValue('q48'.match(o)[0],'4');"# = some true := by kernel_rfl

theorem match_greedy : checked r#"var o={};o[Symbol.match]=null;o.toString=function(){return '\\d+';};o.valueOf=function(){throw new Test262Error('poison');};assert.sameValue('abcdef'.match(o),null);assert.sameValue('--423+7'.match(o)[0],'423');"# = some true := by kernel_rfl

theorem match_lowercase : checked r#"var o={};o[Symbol.match]=null;o.toString=function(){return '[a-z]';};o.valueOf=function(){throw new Test262Error('poison');};assert.sameValue('24y'.match(o)[0],'y');"# = some true := by kernel_rfl

theorem match_whitespace : checked r#"var o={};o[Symbol.match]=null;o.toString=function(){return '\\s';};o.valueOf=function(){throw new Test262Error('poison');};assert.sameValue('x y'.match(o)[0],' ');"# = some true := by kernel_rfl

theorem match_empty : checked r#"var o={};o[Symbol.match]=null;o.toString=function(){return '';};o.valueOf=function(){throw new Test262Error('poison');};assert.sameValue(''.match(o)[0],'');"# = some true := by kernel_rfl

theorem match_wrong_later : checked r#"var o={};o[Symbol.match]=null;o.toString=function(){return '\\d';};o.valueOf=function(){throw new Test262Error('poison');};assert.sameValue('i31'.match(o)[0],'1');"# = some false := by kernel_rfl

theorem match_wrong_width : checked r#"var o={};o[Symbol.match]=null;o.toString=function(){return '3+';};o.valueOf=function(){throw new Test262Error('poison');};assert.sameValue('x333'.match(o)[0],'3');"# = some false := by kernel_rfl

end JsProof.Test262.StringNullMatch.Controls

#print axioms JsProof.Test262.StringNullMatch.Controls.match_digit
#print axioms JsProof.Test262.StringNullMatch.Controls.match_greedy
#print axioms JsProof.Test262.StringNullMatch.Controls.match_lowercase
#print axioms JsProof.Test262.StringNullMatch.Controls.match_whitespace
#print axioms JsProof.Test262.StringNullMatch.Controls.match_empty
#print axioms JsProof.Test262.StringNullMatch.Controls.match_wrong_later
#print axioms JsProof.Test262.StringNullMatch.Controls.match_wrong_width
