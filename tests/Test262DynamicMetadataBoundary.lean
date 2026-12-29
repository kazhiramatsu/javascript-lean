import Test262DynamicMetadata
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicMetadata.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := DynamicMetadata.lexAll s | return false
  return (DynamicMetadata.parse ts).isSome

theorem excluded_shadow_global : admitted r#"var Function=Function();assert.notSameValue(Function,undefined);"# = false := by kernel_rfl
theorem excluded_alien : admitted r#"var wrapped = new Function();assert.sameValue(another.constructor,Function);"# = false := by kernel_rfl
theorem excluded_partial : admitted r#"var wrapped = new Function();assert.sameValue(wrapped.constructor,Function);wrapped();"# = false := by kernel_rfl
theorem excluded_no_assert : admitted r#"var wrapped = new Function();"# = false := by kernel_rfl
theorem excluded_actual_arg : admitted r#"var f=Function("return 1");assert.notSameValue(f,undefined);"# = false := by kernel_rfl
theorem excluded_different_method : admitted r#"assert.sameValue(Function().name,"anonymous");verifyNotEnumerable(Function(),"name");verifyNotWritable(Function(),"name");verifyNotConfigurable(Function(),"name");"# = false := by kernel_rfl

#print axioms JsProof.Test262.DynamicMetadata.Boundary.excluded_shadow_global
#print axioms JsProof.Test262.DynamicMetadata.Boundary.excluded_alien
#print axioms JsProof.Test262.DynamicMetadata.Boundary.excluded_partial
#print axioms JsProof.Test262.DynamicMetadata.Boundary.excluded_no_assert
#print axioms JsProof.Test262.DynamicMetadata.Boundary.excluded_actual_arg
#print axioms JsProof.Test262.DynamicMetadata.Boundary.excluded_different_method
end JsProof.Test262.DynamicMetadata.Boundary
