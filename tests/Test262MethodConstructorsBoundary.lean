import Test262MethodConstructors
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.MethodConstructors.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := MethodConstructors.lexAll s | return false
  return (MethodConstructors.parse ts).isSome

theorem excluded_cross : admitted r#"assert(!isConstructor(JSON.isRawJSON));assert.throws(TypeError,()=>{new JSON.rawJSON();});"# = false := by kernel_rfl
theorem excluded_line : admitted r#"assert(!isConstructor(JSON.rawJSON));assert.throws(TypeError,()
=>{new JSON.rawJSON();});"# = false := by kernel_rfl
theorem excluded_probe_only : admitted r#"assert(!isConstructor(JSON.rawJSON));"# = false := by kernel_rfl
theorem excluded_args : admitted r#"assert(!isConstructor(JSON.rawJSON));assert.throws(TypeError,()=>{new JSON.rawJSON(1);});"# = false := by kernel_rfl

#print axioms JsProof.Test262.MethodConstructors.Boundary.excluded_cross
#print axioms JsProof.Test262.MethodConstructors.Boundary.excluded_line
#print axioms JsProof.Test262.MethodConstructors.Boundary.excluded_probe_only
#print axioms JsProof.Test262.MethodConstructors.Boundary.excluded_args

end JsProof.Test262.MethodConstructors.Boundary
