import Test262NumberSurface
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.NumberSurface.Wrong

private def checked (m : DescriptorScripts.Modes) (helper : Bool) (s : String) : Option Bool := do
  let .ok ts := NumberSurface.lexAll s | none
  let p ← NumberSurface.parse ts
  return NumberSurface.check m helper p

theorem writable_alias : checked .both true r#"assert.sameValue(Number.parseInt,parseInt);verifyProperty(Number,"parseInt",{writable:false,enumerable:false,configurable:false,});"# = some false := by kernel_rfl
theorem wrong_value : checked .both true r#"var info=Object.getOwnPropertyDescriptor(Number,"MAX_SAFE_INTEGER");assert.sameValue(info.set,undefined);assert.sameValue(info.get,undefined);assert.sameValue(info.value,9007199254740990);verifyNotEnumerable(Number,"MAX_SAFE_INTEGER");verifyNotWritable(Number,"MAX_SAFE_INTEGER");verifyNotConfigurable(Number,"MAX_SAFE_INTEGER");"# = some false := by kernel_rfl
theorem wrong_arity : checked .both false r#"assert(Number.hasOwnProperty('length'));assert.sameValue(Number.length,4);"# = some false := by kernel_rfl
theorem wrong_origin : checked .both false r#"assert.sameValue(Function.prototype.isPrototypeOf(Number),false);"# = some false := by kernel_rfl
theorem wrong_test : checked .both false r#"assert.sameValue(isFinite(Number.NaN),true);"# = some false := by kernel_rfl
theorem wrong_enumerability : checked .both false r#"for(var member in Number){assert.notSameValue(member,"EPSILON");}assert(Number.propertyIsEnumerable("EPSILON"));"# = some false := by kernel_rfl
theorem wrong_nan : checked .both true r#"assert.sameValue(Number.NaN,NaN);verifyProperty(Number,"NaN",{writable:true,enumerable:false,configurable:true,});"# = some false := by kernel_rfl

#print axioms JsProof.Test262.NumberSurface.Wrong.writable_alias
#print axioms JsProof.Test262.NumberSurface.Wrong.wrong_value
#print axioms JsProof.Test262.NumberSurface.Wrong.wrong_arity
#print axioms JsProof.Test262.NumberSurface.Wrong.wrong_origin
#print axioms JsProof.Test262.NumberSurface.Wrong.wrong_test
#print axioms JsProof.Test262.NumberSurface.Wrong.wrong_enumerability
#print axioms JsProof.Test262.NumberSurface.Wrong.wrong_nan
end JsProof.Test262.NumberSurface.Wrong
