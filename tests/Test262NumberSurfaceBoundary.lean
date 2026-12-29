import Test262NumberSurface
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.NumberSurface.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := NumberSurface.lexAll s | return false
  return (NumberSurface.parse ts).isSome

theorem excluded_shadow : admitted r#"var verifyNotWritable=Number.MIN_VALUE;verifyNotWritable(Number,"MIN_VALUE",null,3);assert.sameValue(Number.MIN_VALUE,verifyNotWritable);"# = false := by kernel_rfl
theorem excluded_moved : admitted r#"verifyNotEnumerable(Math,"MAX_VALUE");verifyNotWritable(Math,"MAX_VALUE");verifyNotConfigurable(Math,"MAX_VALUE");"# = false := by kernel_rfl
theorem excluded_dangling : admitted r#"for(var member in Number){assert.notSameValue(member,"EPSILON");}assert(!Number.propertyIsEnumerable("EPSILON"));assert(false);"# = false := by kernel_rfl
theorem excluded_wrong_object : admitted r#"var info=Object.getOwnPropertyDescriptor(Number,"EPSILON");assert.sameValue(info.set,undefined);assert.sameValue(info.get,undefined);assert.sameValue(info.value,1);verifyNotEnumerable(Math,"EPSILON");verifyNotWritable(Number,"EPSILON");verifyNotConfigurable(Number,"EPSILON");"# = false := by kernel_rfl
theorem excluded_wrong_reference : admitted r#"var old=Number.MIN_VALUE;verifyNotWritable(Number,"MIN_VALUE",null,3);assert.sameValue(Number.MAX_VALUE,old);"# = false := by kernel_rfl
theorem excluded_line_throw : admitted r#"verifyNotConfigurable(Number,"NaN");try{assert.sameValue(delete Number.NaN,false);}catch(err){if(err instanceof Test262Error){throw
err;}assert(err instanceof TypeError);}"# = false := by kernel_rfl
theorem excluded_changed_catch : admitted r#"verifyNotConfigurable(Number,"NaN");try{assert.sameValue(delete Number.NaN,false);}catch(TypeError){if(TypeError instanceof Test262Error){throw TypeError;}assert(TypeError instanceof TypeError);}"# = false := by kernel_rfl
theorem excluded_unrelated_alias : admitted r#"assert.sameValue(Number.parseFloat,parseFloat);verifyProperty(Number,"parseInt",{writable:true,enumerable:false,configurable:true,});"# = false := by kernel_rfl

#print axioms JsProof.Test262.NumberSurface.Boundary.excluded_shadow
#print axioms JsProof.Test262.NumberSurface.Boundary.excluded_moved
#print axioms JsProof.Test262.NumberSurface.Boundary.excluded_dangling
#print axioms JsProof.Test262.NumberSurface.Boundary.excluded_wrong_object
#print axioms JsProof.Test262.NumberSurface.Boundary.excluded_wrong_reference
#print axioms JsProof.Test262.NumberSurface.Boundary.excluded_line_throw
#print axioms JsProof.Test262.NumberSurface.Boundary.excluded_changed_catch
#print axioms JsProof.Test262.NumberSurface.Boundary.excluded_unrelated_alias
end JsProof.Test262.NumberSurface.Boundary
