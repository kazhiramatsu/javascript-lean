import Test262NumberSurface
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.NumberSurface.Helper

private def checked (m : DescriptorScripts.Modes) (helper : Bool) (s : String) : Option Bool := do
  let .ok ts := NumberSurface.lexAll s | none
  let p ← NumberSurface.parse ts
  return NumberSurface.check m helper p

theorem fresh_copy : checked .both true r#"var info=Object.getOwnPropertyDescriptor(Number,"MIN_SAFE_INTEGER");assert.sameValue(info.set,undefined);assert.sameValue(info.get,undefined);assert.sameValue(info.value,-9007199254740991);verifyNotEnumerable(Number,"MIN_SAFE_INTEGER");verifyNotWritable(Number,"MIN_SAFE_INTEGER");verifyNotConfigurable(Number,"MIN_SAFE_INTEGER");"# = some true := by kernel_rfl
theorem trapped : checked .both true r#"verifyNotConfigurable(Number,"NaN");try{assert.sameValue(delete Number.NaN,false);}catch(err){if(err instanceof Test262Error){throw err;}assert(err instanceof TypeError);}"# = some true := by kernel_rfl
theorem underflow_identity : checked .both true r#"var old=Number.MIN_VALUE;verifyNotWritable(Number,"MIN_VALUE",null,3);assert.sameValue(Number.MIN_VALUE,old);"# = some true := by kernel_rfl
theorem infinite : checked .both true r#"verifyNotWritable(Number,"NEGATIVE_INFINITY",null,2);assert(!isFinite(Number.NEGATIVE_INFINITY));"# = some true := by kernel_rfl
theorem same_alias : checked .both true r#"assert.sameValue(Number.parseInt,parseInt);verifyProperty(Number,"parseInt",{writable:true,enumerable:false,configurable:true,});"# = some true := by kernel_rfl
theorem same_nan : checked .both true r#"assert.sameValue(Number.NaN,NaN);verifyProperty(Number,"NaN",{writable:false,enumerable:false,configurable:false,});"# = some true := by kernel_rfl
theorem frozen_constant : checked .both true r#"verifyNotEnumerable(Number,"EPSILON");verifyNotWritable(Number,"EPSILON");verifyNotConfigurable(Number,"EPSILON");"# = some true := by kernel_rfl

#print axioms JsProof.Test262.NumberSurface.Helper.fresh_copy
#print axioms JsProof.Test262.NumberSurface.Helper.trapped
#print axioms JsProof.Test262.NumberSurface.Helper.underflow_identity
#print axioms JsProof.Test262.NumberSurface.Helper.infinite
#print axioms JsProof.Test262.NumberSurface.Helper.same_alias
#print axioms JsProof.Test262.NumberSurface.Helper.same_nan
#print axioms JsProof.Test262.NumberSurface.Helper.frozen_constant
end JsProof.Test262.NumberSurface.Helper
