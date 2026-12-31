import Test262ArgumentPoisonMetadata
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.ArgumentPoisonMetadata.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := ArgumentPoisonMetadata.lexAll s | return false
  return (ArgumentPoisonMetadata.parse ts).isSome

theorem excluded_directive : admitted r#"const ThrowTypeError=function(){return Object.getOwnPropertyDescriptor(arguments,'callee').get;}();verifyProperty(ThrowTypeError,'length',{value:0,writable:false,enumerable:false,configurable:false,});assert.sameValue(Object.isFrozen(ThrowTypeError),true);"# = false := by kernel_rfl
theorem excluded_escaped : admitted r#"const ThrowTypeError=function(){'use\x20strict';return Object.getOwnPropertyDescriptor(arguments,'callee').get;}();verifyProperty(ThrowTypeError,'length',{value:0,writable:false,enumerable:false,configurable:false,});assert.sameValue(Object.isFrozen(ThrowTypeError),true);"# = false := by kernel_rfl
theorem excluded_newline : admitted r#"const ThrowTypeError=function(){'use strict';return
Object.getOwnPropertyDescriptor(arguments,'callee').get;}();verifyProperty(ThrowTypeError,'length',{value:0,writable:false,enumerable:false,configurable:false,});assert.sameValue(Object.isFrozen(ThrowTypeError),true);"# = false := by kernel_rfl
theorem excluded_caller : admitted r#"const ThrowTypeError=function(){'use strict';return Object.getOwnPropertyDescriptor(arguments,'caller').get;}();verifyProperty(ThrowTypeError,'length',{value:0,writable:false,enumerable:false,configurable:false,});assert.sameValue(Object.isFrozen(ThrowTypeError),true);"# = false := by kernel_rfl
theorem excluded_setter : admitted r#"const ThrowTypeError=function(){'use strict';return Object.getOwnPropertyDescriptor(arguments,'callee').set;}();verifyProperty(ThrowTypeError,'length',{value:0,writable:false,enumerable:false,configurable:false,});assert.sameValue(Object.isFrozen(ThrowTypeError),true);"# = false := by kernel_rfl
theorem excluded_binder : admitted r#"const ThrowTypeError=function(){'use strict';return Object.getOwnPropertyDescriptor(arguments,'callee').get;}();verifyProperty(TypeError,'length',{value:0,writable:false,enumerable:false,configurable:false,});assert.sameValue(Object.isFrozen(ThrowTypeError),true);"# = false := by kernel_rfl
theorem excluded_rebound : admitted r#"const ThrowTypeError=function(){'use strict';return Object.getOwnPropertyDescriptor(arguments,'callee').get;}();verifyProperty(ThrowTypeError,'length',{value:0,writable:false,enumerable:false,configurable:false,});assert.sameValue(Object.isFrozen(TypeError),true);"# = false := by kernel_rfl
theorem excluded_dup : admitted r#"const ThrowTypeError=function(){'use strict';return Object.getOwnPropertyDescriptor(arguments,'callee').get;}();verifyProperty(ThrowTypeError,'length',{value:0,writable:true,writable:false,enumerable:false,configurable:false,});assert.sameValue(Object.isFrozen(ThrowTypeError),true);"# = false := by kernel_rfl

#print axioms JsProof.Test262.ArgumentPoisonMetadata.Boundary.excluded_directive
#print axioms JsProof.Test262.ArgumentPoisonMetadata.Boundary.excluded_escaped
#print axioms JsProof.Test262.ArgumentPoisonMetadata.Boundary.excluded_newline
#print axioms JsProof.Test262.ArgumentPoisonMetadata.Boundary.excluded_caller
#print axioms JsProof.Test262.ArgumentPoisonMetadata.Boundary.excluded_setter
#print axioms JsProof.Test262.ArgumentPoisonMetadata.Boundary.excluded_binder
#print axioms JsProof.Test262.ArgumentPoisonMetadata.Boundary.excluded_rebound
#print axioms JsProof.Test262.ArgumentPoisonMetadata.Boundary.excluded_dup

end JsProof.Test262.ArgumentPoisonMetadata.Boundary
