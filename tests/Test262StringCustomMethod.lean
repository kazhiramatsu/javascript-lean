import Test262StringCustom
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StringCustom.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem method_inherited : checked r#"function Build(){}; Build.prototype.toString=function(){return 'body'};var a=new Build;var b=new String(a);if(b!='body'){throw new Test262Error('value');}"# = some true := by kernel_rfl

theorem method_function : checked r#"function obj(){};obj.valueOf=function(){return true};obj.toString=function(){return new Object()};var z=new String(obj);if(z!='true'){throw new Test262Error('result');}"# = some true := by kernel_rfl

theorem method_override : checked r#"var rec={toString:function(){return 'before'}};rec.toString=function(){return 'after'};var s=new String(rec);if(s!='after'){throw new Test262Error('new');}"# = some true := by kernel_rfl

theorem method_hoist : checked r#"var r={toString:function(){return helper;function helper(){}},valueOf:function(){return 12}};var z=new String(r);if(z!='12'){throw new Test262Error('result');}"# = some true := by kernel_rfl

theorem method_wrong : checked r#"var rec={toString:function(){return 'before'}};rec.toString=function(){return 'after'};var s=new String(rec);if(s!='before'){throw new Test262Error('wrong');}"# = some false := by kernel_rfl

end JsProof.Test262.StringCustom.Controls

#print axioms JsProof.Test262.StringCustom.Controls.method_inherited
#print axioms JsProof.Test262.StringCustom.Controls.method_function
#print axioms JsProof.Test262.StringCustom.Controls.method_override
#print axioms JsProof.Test262.StringCustom.Controls.method_hoist
#print axioms JsProof.Test262.StringCustom.Controls.method_wrong
