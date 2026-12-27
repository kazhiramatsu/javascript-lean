import Test262StringEvalCall
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StringEvalCall.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem value_factory : checked r#"function Base(){this.toString=function(){return 'north';};};Base.prototype.charAt=String.prototype.charAt;var cell=new Base;if(cell.charAt(eval('2'),false,null,{})!=='r'){throw new Test262Error('wrong '+(cell.charAt(eval('2'),false,null,{})));}"# = some true := by kernel_rfl

theorem value_code : checked r#"function Base(){this.toString=function(){return 'north';};};Base.prototype.charCodeAt=String.prototype.charCodeAt;var cell=new Base;if(cell.charCodeAt(eval('2'),true,null,{})!==0x72){throw new Test262Error('wrong '+(cell.charCodeAt(eval('2'),true,null,{})));}"# = some true := by kernel_rfl

theorem value_prior : checked r#"if('xyxy'.indexOf('xy',eval("\"-7\""))!==0){throw new Test262Error('wrong '+('xyxy'.indexOf('xy',eval("\"-7\""))));}"# = some true := by kernel_rfl

theorem value_numeric : checked r#"if('blue'.charAt(eval('0'))!=='b'){throw new Test262Error('wrong '+('blue'.charAt(eval('0'))));}"# = some true := by kernel_rfl

theorem value_max : checked r#"if('small'.slice(eval('4294967294'))!==''){throw new Test262Error('wrong '+('small'.slice(eval('4294967294'))));}"# = some true := by kernel_rfl

theorem value_escape : checked r#"if('lure'.indexOf(eval("'\\u0075'"))!==1){throw new Test262Error('wrong '+('lure'.indexOf(eval("'\\u0075'"))));}"# = some true := by kernel_rfl

theorem value_tail : checked r#"if('world'.substring(eval('2'),4)!=='rl'){throw new Test262Error('wrong '+('world'.substring(eval('2'),4)));}"# = some true := by kernel_rfl

end JsProof.Test262.StringEvalCall.Controls

#print axioms JsProof.Test262.StringEvalCall.Controls.value_factory
#print axioms JsProof.Test262.StringEvalCall.Controls.value_code
#print axioms JsProof.Test262.StringEvalCall.Controls.value_prior
#print axioms JsProof.Test262.StringEvalCall.Controls.value_numeric
#print axioms JsProof.Test262.StringEvalCall.Controls.value_max
#print axioms JsProof.Test262.StringEvalCall.Controls.value_escape
#print axioms JsProof.Test262.StringEvalCall.Controls.value_tail
