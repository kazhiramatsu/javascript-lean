import Test262BoxedMethod
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BoxedMethod.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem assign_alias : checked r#"assert.throws(TypeError,()=>{var a=new String();a.myMethod=Boolean.prototype.valueOf;var result=a.myMethod();});"# = some true := by kernel_rfl

theorem assign_inherited : checked r#"assert.throws(TypeError,()=>{var q={x:1};q.valueOf=Number.prototype.valueOf;q.valueOf();});"# = some true := by kernel_rfl

theorem assign_date : checked r#"assert.throws(TypeError,()=>{var q=new Date();q.valueOf=Boolean.prototype.valueOf;q.valueOf(1);});"# = some true := by kernel_rfl

theorem assign_own : checked r#"var x=new Boolean();x.alias=Number.prototype.valueOf;assert.throws(TypeError,function(){x.alias();});"# = some true := by kernel_rfl

theorem assign_wrong : checked r#"var a=new Boolean(true);a.myMethod=Boolean.prototype.valueOf;assert.throws(TypeError,()=>{a.myMethod();});"# = some false := by kernel_rfl

theorem assign_error : checked r#"assert.throws(RangeError,()=>{var z=new Object();z.valueOf=Number.prototype.valueOf;z.valueOf();});"# = some false := by kernel_rfl

end JsProof.Test262.BoxedMethod.Controls

#print axioms JsProof.Test262.BoxedMethod.Controls.assign_alias
#print axioms JsProof.Test262.BoxedMethod.Controls.assign_inherited
#print axioms JsProof.Test262.BoxedMethod.Controls.assign_date
#print axioms JsProof.Test262.BoxedMethod.Controls.assign_own
#print axioms JsProof.Test262.BoxedMethod.Controls.assign_wrong
#print axioms JsProof.Test262.BoxedMethod.Controls.assign_error
