import Test262StringOverride
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringOverride.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_wrong_restore : accepted "var old=Function.prototype.toString;Function.prototype.toString=function(){return 'marker'};var answer=new String(function(){});Function.prototype.toString=answer;if(answer!='marker'){throw new Test262Error('result '+answer);}" = false := by kernel_rfl

theorem excluded_changing : accepted "var old=Function.prototype.toString;Function.prototype.toString=function(){return 'marker'};var answer=new String(function(){});Array.prototype.toString=old;if(answer!='marker'){throw new Test262Error('result '+answer);}" = false := by kernel_rfl

theorem excluded_missing : accepted "var old=Function.prototype.toString;Function.prototype.toString=function(){return 'marker'};var answer=new String(function(){});if(answer!='marker'){throw new Test262Error('result '+answer);}" = false := by kernel_rfl

theorem excluded_wrong_binding : accepted "var old=Function.prototype.toString;Function.prototype.toString=function(){return 'marker'};var answer=new String(function(){});Function.prototype.toString=old;if(other!='marker'){throw new Test262Error('result '+answer);}" = false := by kernel_rfl

theorem excluded_shadowed : accepted "var old=Function.prototype.toString;Function.prototype.toString=function(){return 'marker'};var old=new String(function(){});Function.prototype.toString=old;if(answer!='marker'){throw new Test262Error('result '+answer);}" = false := by kernel_rfl

theorem excluded_intrinsic : accepted "var String=Function.prototype.toString;Function.prototype.toString=function(){return 'marker'};var answer=new String(function(){});Function.prototype.toString=old;if(answer!='marker'){throw new Test262Error('result '+answer);}" = false := by kernel_rfl

theorem excluded_abrupt : accepted "var old=Function.prototype.toString;Function.prototype.toString=function(){return\n'marker'};var answer=new String(function(){});Function.prototype.toString=old;if(answer!='marker'){throw new Test262Error('result '+answer);}" = false := by kernel_rfl

theorem excluded_invoke : accepted "var old=Function.prototype.toString;Function.prototype.toString=function(){return 'marker'};var answer=new String(function(){}());Function.prototype.toString=old;if(answer!='marker'){throw new Test262Error('result '+answer);}" = false := by kernel_rfl

end JsProof.Test262.StringOverride.Boundary

#print axioms JsProof.Test262.StringOverride.Boundary.excluded_wrong_restore
#print axioms JsProof.Test262.StringOverride.Boundary.excluded_changing
#print axioms JsProof.Test262.StringOverride.Boundary.excluded_missing
#print axioms JsProof.Test262.StringOverride.Boundary.excluded_wrong_binding
#print axioms JsProof.Test262.StringOverride.Boundary.excluded_shadowed
#print axioms JsProof.Test262.StringOverride.Boundary.excluded_intrinsic
#print axioms JsProof.Test262.StringOverride.Boundary.excluded_abrupt
#print axioms JsProof.Test262.StringOverride.Boundary.excluded_invoke
