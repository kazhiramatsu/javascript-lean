import Test262FunctionInstance
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.FunctionInstance.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := FunctionInstance.lexAll s | none
  let c ← FunctionInstance.parse ts
  return FunctionInstance.check c

theorem stale_instance : checked r#"var Maker=function(){}; var item=new Maker(); Maker.prototype={}; assert.sameValue(Maker[Symbol.hasInstance](item),true);"# = some false := by kernel_rfl
theorem invalid_error : checked r#"var Maker=function(){}; Maker.prototype='abc'; assert.throws(Test262Error,function(){Maker[Symbol.hasInstance]({});});"# = some false := by kernel_rfl
theorem null_chain : checked r#"var Maker=function(){}; var value=Object.create(null); assert.sameValue(Maker[Symbol.hasInstance](value),true);"# = some false := by kernel_rfl
theorem trap_class : checked r#"var view=new Proxy({}, {getPrototypeOf:function(){throw new Test262Error();}}); var Maker=function(){}; assert.throws(TypeError,function(){Maker[Symbol.hasInstance](view);});"# = some false := by kernel_rfl
theorem primitive_first : checked r#"var fetch=Object.getOwnPropertyDescriptor({get item(){}},'item').get; Object.defineProperty(fetch,'prototype',{get:function(){throw new Test262Error();}}); assert.throws(Test262Error,function(){fetch[Symbol.hasInstance](null);});"# = some false := by kernel_rfl
theorem not_a_function : checked r#"assert.sameValue(Function.prototype[Symbol.hasInstance].call(),true);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.FunctionInstance.Wrong.stale_instance
#print axioms JsProof.Test262.FunctionInstance.Wrong.invalid_error
#print axioms JsProof.Test262.FunctionInstance.Wrong.null_chain
#print axioms JsProof.Test262.FunctionInstance.Wrong.trap_class
#print axioms JsProof.Test262.FunctionInstance.Wrong.primitive_first
#print axioms JsProof.Test262.FunctionInstance.Wrong.not_a_function

end JsProof.Test262.FunctionInstance.Wrong
