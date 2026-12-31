import Test262ArgumentPoisonMetadata
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.ArgumentPoisonMetadata.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := ArgumentPoisonMetadata.lexAll s | none
  let c ← ArgumentPoisonMetadata.parse ts
  return ArgumentPoisonMetadata.check c

theorem zero_arity : checked r#"const ThrowTypeError=function(){'use strict';return Object.getOwnPropertyDescriptor(arguments,'callee').get;}();verifyProperty(ThrowTypeError,'length',{value:0,writable:false,enumerable:false,configurable:false,});assert.sameValue(Object.isFrozen(ThrowTypeError),true);"# = some true := by kernel_rfl
theorem anonymous : checked r#"const ThrowTypeError=function(){'use strict';return Object.getOwnPropertyDescriptor(arguments,'callee').get;}();verifyProperty(ThrowTypeError,'name',{value:'',writable:false,enumerable:false,configurable:false,});assert.sameValue(Object.isFrozen(ThrowTypeError),true);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.ArgumentPoisonMetadata.Ordinary.zero_arity
#print axioms JsProof.Test262.ArgumentPoisonMetadata.Ordinary.anonymous

end JsProof.Test262.ArgumentPoisonMetadata.Ordinary
