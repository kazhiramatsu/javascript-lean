import Test262StringOverride
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StringOverride.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem probe_same : checked r#"var old=Function.prototype.toString;Function.prototype.toString=function(){return 'marker'};var answer=new String(function(){});Function.prototype.toString=old;if(answer!='marker'){throw new Test262Error('result '+answer);}"# = some true := by kernel_rfl

theorem probe_array : checked r#"var old=Array.prototype.toString;Array.prototype.toString=function(){return 'marker'};var answer=String(new Array);Array.prototype.toString=old;if(answer!=='marker'){throw new Test262Error('result '+answer);}"# = some true := by kernel_rfl

theorem probe_object : checked r#"var old=Object.prototype.toString;Object.prototype.toString=function(){return 'marker'};var answer=new String({});Object.prototype.toString=old;if(answer!='marker'){throw new Test262Error('result '+answer);}"# = some true := by kernel_rfl

theorem probe_mismatch : checked r#"var old=Function.prototype.toString;Function.prototype.toString=function(){return 'marker'};var answer=String({});Function.prototype.toString=old;if(answer!=='[object Object]'){throw new Test262Error('result '+answer);}"# = some true := by kernel_rfl

theorem probe_array_real : checked r#"var old=Object.prototype.toString;Object.prototype.toString=function(){return 'marker'};var answer=String(new Array());Object.prototype.toString=old;if(answer!==''){throw new Test262Error('result '+answer);}"# = some true := by kernel_rfl

theorem probe_type : checked r#"var old=Array.prototype.toString;Array.prototype.toString=function(){return 'marker'};var answer=new String(new Array);Array.prototype.toString=old;if(answer!=''){throw new Test262Error('result '+answer);}"# = some false := by kernel_rfl

theorem probe_wrong : checked r#"var old=Array.prototype.toString;Array.prototype.toString=function(){return 'marker'};var answer=String({});Array.prototype.toString=old;if(answer!=='marker'){throw new Test262Error('result '+answer);}"# = some false := by kernel_rfl

theorem probe_constructor : checked r#"var old=Object.prototype.toString;Object.prototype.toString=function(){return 'marker'};var answer=new String({});Object.prototype.toString=old;if(answer!=='marker'){throw new Test262Error('result '+answer);}"# = some false := by kernel_rfl

end JsProof.Test262.StringOverride.Controls

#print axioms JsProof.Test262.StringOverride.Controls.probe_same
#print axioms JsProof.Test262.StringOverride.Controls.probe_array
#print axioms JsProof.Test262.StringOverride.Controls.probe_object
#print axioms JsProof.Test262.StringOverride.Controls.probe_mismatch
#print axioms JsProof.Test262.StringOverride.Controls.probe_array_real
#print axioms JsProof.Test262.StringOverride.Controls.probe_type
#print axioms JsProof.Test262.StringOverride.Controls.probe_wrong
#print axioms JsProof.Test262.StringOverride.Controls.probe_constructor
