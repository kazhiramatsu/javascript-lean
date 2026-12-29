import Test262JSONWrapper
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.JSONWrapper.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := JSONWrapper.lexAll s | return false
  return (JSONWrapper.parse ts).isSome

theorem excluded_assignment : admitted r#"Object.defineProperty(Object.prototype,'',{set:function(){throw new Test262Error('bad write');},});var holder;JSON.parse('7',function(){holder=Object;});assert.sameValue(typeof holder,'object');assert.sameValue(Object.getPrototypeOf(holder),Object.prototype);assert.sameValue(Object.getOwnPropertyNames(holder).length,1);assert(Object.isExtensible(holder));verifyProperty(holder,'',{value:7,writable:true,enumerable:true,configurable:true,});"# = false := by kernel_rfl
theorem excluded_inherited_get : admitted r#"Object.defineProperty(Object.prototype,'',{get:function(){throw new Test262Error('bad write');},});var holder;JSON.parse('7',function(){holder=this;});assert.sameValue(typeof holder,'object');assert.sameValue(Object.getPrototypeOf(holder),Object.prototype);assert.sameValue(Object.getOwnPropertyNames(holder).length,1);assert(Object.isExtensible(holder));verifyProperty(holder,'',{value:7,writable:true,enumerable:true,configurable:true,});"# = false := by kernel_rfl
theorem excluded_shadowed : admitted r#"Object.defineProperty(Object.prototype,'',{set:function(){throw new Test262Error('bad write');},});var Object;JSON.parse('7',function(){Object=this;});assert.sameValue(typeof Object,'object');assert.sameValue(Object.getPrototypeOf(Object),Object.prototype);assert.sameValue(Object.getOwnPropertyNames(Object).length,1);assert(Object.isExtensible(Object));verifyProperty(Object,'',{value:7,writable:true,enumerable:true,configurable:true,});"# = false := by kernel_rfl
theorem excluded_line_throw : admitted r#"Object.defineProperty(Object.prototype,'',{set:function(){throw
new Test262Error('bad write');},});var holder;JSON.parse('7',function(){holder=this;});assert.sameValue(typeof holder,'object');assert.sameValue(Object.getPrototypeOf(holder),Object.prototype);assert.sameValue(Object.getOwnPropertyNames(holder).length,1);assert(Object.isExtensible(holder));verifyProperty(holder,'',{value:7,writable:true,enumerable:true,configurable:true,});"# = false := by kernel_rfl
theorem excluded_no_read : admitted r#"Object.defineProperty(Object.prototype,'',{set:function(){throw new Test262Error('bad write');},});var holder;JSON.parse('7',function(){holder=this;});assert.sameValue(typeof holder,'object');assert.sameValue(Object.getPrototypeOf(holder),Object.prototype);assert.sameValue(Object.getOwnPropertyNames(holder).length,1);verifyProperty(holder,'',{value:7,writable:true,enumerable:true,configurable:true,});"# = false := by kernel_rfl
theorem excluded_restore : admitted r#"Object.defineProperty(Object.prototype,'',{set:function(){throw new Test262Error('bad write');},});var holder;JSON.parse('7',function(){holder=this;});assert.sameValue(typeof holder,'object');assert.sameValue(Object.getPrototypeOf(holder),Object.prototype);assert.sameValue(Object.getOwnPropertyNames(holder).length,1);assert(Object.isExtensible(holder));verifyProperty(holder,'',{value:7,writable:true,enumerable:true,configurable:true,},{restore:true});"# = false := by kernel_rfl

#print axioms JsProof.Test262.JSONWrapper.Boundary.excluded_assignment
#print axioms JsProof.Test262.JSONWrapper.Boundary.excluded_inherited_get
#print axioms JsProof.Test262.JSONWrapper.Boundary.excluded_shadowed
#print axioms JsProof.Test262.JSONWrapper.Boundary.excluded_line_throw
#print axioms JsProof.Test262.JSONWrapper.Boundary.excluded_no_read
#print axioms JsProof.Test262.JSONWrapper.Boundary.excluded_restore

end JsProof.Test262.JSONWrapper.Boundary
