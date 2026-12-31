import Test262FunctionProtoFields
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.FunctionProtoFields.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := FunctionProtoFields.lexAll s | none
  let c ← FunctionProtoFields.parse ts
  return FunctionProtoFields.check c

theorem deleted_length : checked r#"verifyProperty(Function.prototype,'length',{value:0,writable:false,enumerable:false,configurable:true});
assert.sameValue(Function.prototype.length,undefined);"# = some true := by kernel_rfl
theorem multiple : checked r#"verifyProperty(Function.prototype,'length',{value:0,writable:false,enumerable:false,configurable:true});
assert.throws(TypeError,()=>Function.prototype.caller);assert.throws(TypeError,()=>Function.prototype.arguments);assert.throws(TypeError,()=>Function.prototype.caller);"# = some true := by kernel_rfl
theorem interleaved : checked r#"verifyProperty(Function.prototype,'length',{value:0,writable:false,enumerable:false,configurable:true});
assert.throws(TypeError,()=>Function.prototype.arguments);assert.sameValue(Function.prototype.callee,undefined);assert.throws(TypeError,()=>Function.prototype.caller);assert.sameValue(Function.prototype.prototype,undefined);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.FunctionProtoFields.Ordinary.deleted_length
#print axioms JsProof.Test262.FunctionProtoFields.Ordinary.multiple
#print axioms JsProof.Test262.FunctionProtoFields.Ordinary.interleaved

end JsProof.Test262.FunctionProtoFields.Ordinary
