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

theorem errors_factory : checked r#"function Base(){this.toString=function(){return 'north';};};Base.prototype.charAt=String.prototype.charAt;var cell=new Base;if(cell.charAt(eval('2'),false,null,{})!=='o'){throw new Test262Error('wrong '+(cell.charAt(eval('2'),false,null,{})));}"# = some false := by kernel_rfl

theorem errors_code : checked r#"function Base(){this.toString=function(){return 'north';};};Base.prototype.charCodeAt=String.prototype.charCodeAt;var cell=new Base;if(cell.charCodeAt(eval('2'),true,null,{})!==72){throw new Test262Error('wrong '+(cell.charCodeAt(eval('2'),true,null,{})));}"# = some false := by kernel_rfl

theorem errors_string : checked r#"if('xyxy'.indexOf('xy',eval("\"-7\""))!==2){throw new Test262Error('wrong '+('xyxy'.indexOf('xy',eval("\"-7\""))));}"# = some false := by kernel_rfl

theorem errors_default : checked r#"if('blue'.charAt(eval('0'))!=='l'){throw new Test262Error('wrong '+('blue'.charAt(eval('0'))));}"# = some false := by kernel_rfl

end JsProof.Test262.StringEvalCall.Controls

#print axioms JsProof.Test262.StringEvalCall.Controls.errors_factory
#print axioms JsProof.Test262.StringEvalCall.Controls.errors_code
#print axioms JsProof.Test262.StringEvalCall.Controls.errors_string
#print axioms JsProof.Test262.StringEvalCall.Controls.errors_default
