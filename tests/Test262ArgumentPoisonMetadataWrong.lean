import Test262ArgumentPoisonMetadata
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.ArgumentPoisonMetadata.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := ArgumentPoisonMetadata.lexAll s | none
  let c ← ArgumentPoisonMetadata.parse ts
  return ArgumentPoisonMetadata.check c

theorem bad_integrity : checked r#"const ThrowTypeError=function(){'use strict';return Object.getOwnPropertyDescriptor(arguments,'callee').get;}();verifyProperty(ThrowTypeError,'length',{value:0,writable:false,enumerable:false,configurable:false,});assert.sameValue(Object.isFrozen(ThrowTypeError),false);"# = some false := by kernel_rfl
theorem bad_arity : checked r#"const ThrowTypeError=function(){'use strict';return Object.getOwnPropertyDescriptor(arguments,'callee').get;}();verifyProperty(ThrowTypeError,'length',{value:1,writable:false,enumerable:false,configurable:false,});assert.sameValue(Object.isFrozen(ThrowTypeError),true);"# = some false := by kernel_rfl
theorem bad_name : checked r#"const ThrowTypeError=function(){'use strict';return Object.getOwnPropertyDescriptor(arguments,'callee').get;}();verifyProperty(ThrowTypeError,'name',{value:'x',writable:false,enumerable:false,configurable:false,});assert.sameValue(Object.isFrozen(ThrowTypeError),true);"# = some false := by kernel_rfl
theorem bad_writable : checked r#"const ThrowTypeError=function(){'use strict';return Object.getOwnPropertyDescriptor(arguments,'callee').get;}();verifyProperty(ThrowTypeError,'length',{value:0,writable:true,enumerable:false,configurable:false,});assert.sameValue(Object.isFrozen(ThrowTypeError),true);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.ArgumentPoisonMetadata.Wrong.bad_integrity
#print axioms JsProof.Test262.ArgumentPoisonMetadata.Wrong.bad_arity
#print axioms JsProof.Test262.ArgumentPoisonMetadata.Wrong.bad_name
#print axioms JsProof.Test262.ArgumentPoisonMetadata.Wrong.bad_writable

end JsProof.Test262.ArgumentPoisonMetadata.Wrong
