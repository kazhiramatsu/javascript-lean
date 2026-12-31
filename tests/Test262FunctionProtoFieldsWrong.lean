import Test262FunctionProtoFields
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.FunctionProtoFields.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := FunctionProtoFields.lexAll s | none
  let c ← FunctionProtoFields.parse ts
  return FunctionProtoFields.check c

theorem remembered : checked r#"verifyProperty(Function.prototype,'length',{value:0,writable:false,enumerable:false,configurable:true});
assert.sameValue(Function.prototype.length,0);"# = some false := by kernel_rfl
theorem bad_attribute : checked r#"verifyProperty(Function.prototype,'length',{value:0,writable:true,enumerable:false,configurable:true});
assert.throws(TypeError,()=>Function.prototype.arguments);"# = some false := by kernel_rfl
theorem wrong_value : checked r#"verifyProperty(Function.prototype,'length',{value:3,writable:false,enumerable:false,configurable:true});
assert.sameValue(Function.prototype.length,undefined);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.FunctionProtoFields.Wrong.remembered
#print axioms JsProof.Test262.FunctionProtoFields.Wrong.bad_attribute
#print axioms JsProof.Test262.FunctionProtoFields.Wrong.wrong_value

end JsProof.Test262.FunctionProtoFields.Wrong
