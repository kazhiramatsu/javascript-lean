import Test262StringSurfaceHelper
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringSurfaceHelper.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_inactive : accepted "if(String.length!==1){throw new Test262Error('missing helper');}" = false := by kernel_rfl

theorem excluded_writable : accepted "verifyNotWritable(String,'prototype',String,42);" = false := by kernel_rfl

theorem excluded_wrong_field : accepted "var s=new String('');verifyProperty(s,'length',{enumerable:false,enumerable:false,writable:false});" = false := by kernel_rfl

theorem excluded_missing_field : accepted "var s=new String('');verifyProperty(s,'length',{writable:false});" = false := by kernel_rfl

theorem excluded_delete_other : accepted "verifyNotConfigurable(String,'prototype'); try{if((delete String.length)!==false){throw new Test262Error('wrong');}}catch(err){if(err instanceof Test262Error)throw err;assert(err instanceof TypeError);}" = false := by kernel_rfl

theorem excluded_wrong_exception : accepted "verifyNotConfigurable(String,'prototype'); try{if((delete String.prototype)!==false){throw new Test262Error('deletion');}}catch(e){if(e instanceof Test262Error)throw e;assert(e instanceof RangeError);}" = false := by kernel_rfl

theorem excluded_wrong_catch : accepted "verifyNotConfigurable(String,'prototype'); try{if((delete String.prototype)!==false){throw new Test262Error('deletion');}}catch(e){if(e instanceof Test262Error)throw other;assert(e instanceof TypeError);}" = false := by kernel_rfl

theorem excluded_unused : accepted "verifyNotWritable(String,'prototype',null,function(){sideEffect()});" = false := by kernel_rfl

end JsProof.Test262.StringSurfaceHelper.Boundary

#print axioms JsProof.Test262.StringSurfaceHelper.Boundary.excluded_inactive
#print axioms JsProof.Test262.StringSurfaceHelper.Boundary.excluded_writable
#print axioms JsProof.Test262.StringSurfaceHelper.Boundary.excluded_wrong_field
#print axioms JsProof.Test262.StringSurfaceHelper.Boundary.excluded_missing_field
#print axioms JsProof.Test262.StringSurfaceHelper.Boundary.excluded_delete_other
#print axioms JsProof.Test262.StringSurfaceHelper.Boundary.excluded_wrong_exception
#print axioms JsProof.Test262.StringSurfaceHelper.Boundary.excluded_wrong_catch
#print axioms JsProof.Test262.StringSurfaceHelper.Boundary.excluded_unused
