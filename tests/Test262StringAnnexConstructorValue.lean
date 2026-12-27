import Test262StringAnnexConstructor
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StringAnnexConstructor.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem value_arguments : checked r#"assert(!isConstructor(String.prototype.substr));assert.throws(TypeError,()=>{new String.prototype.substr(1,2);});"# = some true := by kernel_rfl

theorem value_function : checked r#"assert(!isConstructor(String.prototype.substr));assert.throws(TypeError,function(){new String.prototype.substr(1,2);});"# = some true := by kernel_rfl

theorem value_repeat : checked r#"assert(!isConstructor(String.prototype.substr));assert.throws(TypeError,()=>{new String.prototype.substr(1,2);});assert.throws(TypeError,()=>{new String.prototype.substr();});"# = some true := by kernel_rfl

end JsProof.Test262.StringAnnexConstructor.Controls

#print axioms JsProof.Test262.StringAnnexConstructor.Controls.value_arguments
#print axioms JsProof.Test262.StringAnnexConstructor.Controls.value_function
#print axioms JsProof.Test262.StringAnnexConstructor.Controls.value_repeat
