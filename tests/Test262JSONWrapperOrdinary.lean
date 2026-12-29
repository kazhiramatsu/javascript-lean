import Test262JSONWrapper
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.JSONWrapper.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := JSONWrapper.lexAll s | none
  let c ← JSONWrapper.parse ts
  return JSONWrapper.check c

theorem holder_read : checked r#"Object.defineProperty(Object.prototype,'',{set:function(){throw new Test262Error('bad write');},});var holder;JSON.parse('7',function(){holder=this;});assert.sameValue(typeof holder,'object');assert.sameValue(Object.getPrototypeOf(holder),Object.prototype);assert.sameValue(Object.getOwnPropertyNames(holder).length,1);assert(Object.isExtensible(holder));verifyProperty(holder,'',{value:7,writable:true,enumerable:true,configurable:true,});"# = some true := by kernel_rfl
theorem zero_trial : checked r#"Object.defineProperty(Object.prototype,'',{set:function(){throw new Test262Error('bad write');},});var holder;JSON.parse('0',function(){holder=this;});assert.sameValue(typeof holder,'object');assert.sameValue(Object.getPrototypeOf(holder),Object.prototype);assert.sameValue(Object.getOwnPropertyNames(holder).length,1);assert(Object.isExtensible(holder));verifyProperty(holder,'',{value:0,writable:true,enumerable:true,configurable:true,});"# = some true := by kernel_rfl
theorem maximum_safe : checked r#"Object.defineProperty(Object.prototype,'',{set:function(){throw new Test262Error('bad write');},});var holder;JSON.parse('9007199254740991',function(){holder=this;});assert.sameValue(typeof holder,'object');assert.sameValue(Object.getPrototypeOf(holder),Object.prototype);assert.sameValue(Object.getOwnPropertyNames(holder).length,1);assert(Object.isExtensible(holder));verifyProperty(holder,'',{value:9007199254740991,writable:true,enumerable:true,configurable:true,});"# = some true := by kernel_rfl

#print axioms JsProof.Test262.JSONWrapper.Ordinary.holder_read
#print axioms JsProof.Test262.JSONWrapper.Ordinary.zero_trial
#print axioms JsProof.Test262.JSONWrapper.Ordinary.maximum_safe

end JsProof.Test262.JSONWrapper.Ordinary
