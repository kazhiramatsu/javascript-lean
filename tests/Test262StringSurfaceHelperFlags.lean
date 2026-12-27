import Test262StringSurfaceHelper
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StringSurfaceHelper.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem flags_empty : checked r#"var z=new String('');verifyProperty(z,'length',{writable:false,configurable:false,enumerable:false,});assert.sameValue(z.length,0);"# = some true := by kernel_rfl

theorem flags_pair : checked r#"var s=new String('\ud83d\ude00');verifyProperty(s,'length',{enumerable:false,configurable:false,writable:false});assert.sameValue(s.length,2);"# = some true := by kernel_rfl

theorem flags_enumerable : checked r#"var s=new String('one');verifyProperty(s,'length',{enumerable:true,configurable:false,writable:false});"# = some false := by kernel_rfl

theorem flags_configurable : checked r#"var s=new String('two');verifyProperty(s,'length',{enumerable:false,configurable:true,writable:false});"# = some false := by kernel_rfl

theorem flags_writable : checked r#"var s=new String('three');verifyProperty(s,'length',{enumerable:false,configurable:false,writable:true});"# = some false := by kernel_rfl

end JsProof.Test262.StringSurfaceHelper.Controls

#print axioms JsProof.Test262.StringSurfaceHelper.Controls.flags_empty
#print axioms JsProof.Test262.StringSurfaceHelper.Controls.flags_pair
#print axioms JsProof.Test262.StringSurfaceHelper.Controls.flags_enumerable
#print axioms JsProof.Test262.StringSurfaceHelper.Controls.flags_configurable
#print axioms JsProof.Test262.StringSurfaceHelper.Controls.flags_writable
