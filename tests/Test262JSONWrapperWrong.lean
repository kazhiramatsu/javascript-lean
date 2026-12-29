import Test262JSONWrapper
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.JSONWrapper.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := JSONWrapper.lexAll s | none
  let c ← JSONWrapper.parse ts
  return JSONWrapper.check c

theorem holder_length : checked r#"Object.defineProperty(Object.prototype,'',{set:function(){throw new Test262Error('bad write');},});var holder;JSON.parse('7',function(){holder=this;});assert.sameValue(typeof holder,'object');assert.sameValue(Object.getPrototypeOf(holder),Object.prototype);assert.sameValue(Object.getOwnPropertyNames(holder).length,2);assert(Object.isExtensible(holder));verifyProperty(holder,'',{value:7,writable:true,enumerable:true,configurable:true,});"# = some false := by kernel_rfl
theorem holder_flag : checked r#"Object.defineProperty(Object.prototype,'',{set:function(){throw new Test262Error('bad write');},});var holder;JSON.parse('7',function(){holder=this;});assert.sameValue(typeof holder,'object');assert.sameValue(Object.getPrototypeOf(holder),Object.prototype);assert.sameValue(Object.getOwnPropertyNames(holder).length,1);assert(Object.isExtensible(holder));verifyProperty(holder,'',{value:7,writable:true,enumerable:false,configurable:true,});"# = some false := by kernel_rfl
theorem wrong_data : checked r#"Object.defineProperty(Object.prototype,'',{set:function(){throw new Test262Error('bad write');},});var holder;JSON.parse('7',function(){holder=this;});assert.sameValue(typeof holder,'object');assert.sameValue(Object.getPrototypeOf(holder),Object.prototype);assert.sameValue(Object.getOwnPropertyNames(holder).length,1);assert(Object.isExtensible(holder));verifyProperty(holder,'',{value:6,writable:true,enumerable:true,configurable:true,});"# = some false := by kernel_rfl

#print axioms JsProof.Test262.JSONWrapper.Wrong.holder_length
#print axioms JsProof.Test262.JSONWrapper.Wrong.holder_flag
#print axioms JsProof.Test262.JSONWrapper.Wrong.wrong_data

end JsProof.Test262.JSONWrapper.Wrong
