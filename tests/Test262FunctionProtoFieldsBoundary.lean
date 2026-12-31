import Test262FunctionProtoFields
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.FunctionProtoFields.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := FunctionProtoFields.lexAll s | return false
  return (FunctionProtoFields.parse ts).isSome

theorem excluded_restore : admitted r#"verifyProperty(Function.prototype,'length',{value:0,writable:false,enumerable:false,configurable:true},{restore:true});
assert.sameValue(Function.prototype.length,undefined);"# = false := by kernel_rfl
theorem excluded_computed : admitted r#"verifyProperty(Function['prototype'],'length',{value:0,writable:false,enumerable:false,configurable:true});
assert.sameValue(Function.prototype.length,undefined);"# = false := by kernel_rfl
theorem excluded_split : admitted r#"verifyProperty(Function.prototype,'length',{value:0,writable:false,enumerable:false,configurable:true});
assert.throws(TypeError,()
=>Function.prototype.caller);"# = false := by kernel_rfl
theorem excluded_wrong_key : admitted r#"verifyProperty(Function.prototype,'length',{value:0,writable:false,enumerable:false,configurable:true});
assert.throws(TypeError,()=>Function.prototype.prototype);"# = false := by kernel_rfl
theorem excluded_binding : admitted r#"verifyProperty(Function.prototype,'length',{value:0,writable:false,enumerable:false,configurable:true});
assert.sameValue(Function.prototype.length,this);"# = false := by kernel_rfl
theorem excluded_substitute : admitted r#"verifyProperty(Function.prototype,'name',{value:0,writable:false,enumerable:false,configurable:true});
assert.sameValue(Function.prototype.length,undefined);"# = false := by kernel_rfl
theorem excluded_write : admitted r#"verifyProperty(Function.prototype,'length',{value:0,writable:false,enumerable:false,configurable:true});
assert.sameValue(Function.prototype.length,undefined);Function.prototype.callee=4;"# = false := by kernel_rfl

#print axioms JsProof.Test262.FunctionProtoFields.Boundary.excluded_restore
#print axioms JsProof.Test262.FunctionProtoFields.Boundary.excluded_computed
#print axioms JsProof.Test262.FunctionProtoFields.Boundary.excluded_split
#print axioms JsProof.Test262.FunctionProtoFields.Boundary.excluded_wrong_key
#print axioms JsProof.Test262.FunctionProtoFields.Boundary.excluded_binding
#print axioms JsProof.Test262.FunctionProtoFields.Boundary.excluded_substitute
#print axioms JsProof.Test262.FunctionProtoFields.Boundary.excluded_write

end JsProof.Test262.FunctionProtoFields.Boundary
