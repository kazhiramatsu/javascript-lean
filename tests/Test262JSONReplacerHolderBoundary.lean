import Test262JSONReplacerHolder
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.JSONReplacerHolder.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := JSONReplacerHolder.lexAll s | return false
  return (JSONReplacerHolder.parse ts).isSome

theorem excluded_shadow : admitted r#"Object.defineProperty(Object.prototype,"",{set:function(){throw new Test262Error();}});var item={};var item;JSON.stringify(item,function(){h=this;});assert.sameValue(typeof h,"object");assert.sameValue(Object.getPrototypeOf(h),Object.prototype);assert.sameValue(Object.getOwnPropertyNames(h).length,1);assert(Object.isExtensible(h));verifyProperty(h,"",{value:item,writable:true,enumerable:true,configurable:true});"# = false := by kernel_rfl
theorem excluded_unbound : admitted r#"Object.defineProperty(Object.prototype,"",{set:function(){throw new Test262Error();}});var item={};var h;JSON.stringify(item,function(){y=this;});assert.sameValue(typeof h,"object");assert.sameValue(Object.getPrototypeOf(h),Object.prototype);assert.sameValue(Object.getOwnPropertyNames(h).length,1);assert(Object.isExtensible(h));verifyProperty(h,"",{value:item,writable:true,enumerable:true,configurable:true});"# = false := by kernel_rfl
theorem excluded_other : admitted r#"Object.defineProperty(Object.prototype,"",{set:function(){throw new Test262Error();}});var item={};var h;JSON.stringify(item,function(){h=this;});assert.sameValue(typeof h,"object");assert.sameValue(Object.getPrototypeOf(h),Object.prototype);assert.sameValue(Object.getOwnPropertyNames(h).length,1);assert(Object.isExtensible(h));verifyProperty(h,"",{value:h,writable:true,enumerable:true,configurable:true});"# = false := by kernel_rfl
theorem excluded_mutation : admitted r#"Object.defineProperty(Object.prototype,"",{set:function(){throw new Test262Error();}});var item={};var h;JSON.stringify(item,function(){h=this;item.x=2;});assert.sameValue(typeof h,"object");assert.sameValue(Object.getPrototypeOf(h),Object.prototype);assert.sameValue(Object.getOwnPropertyNames(h).length,1);assert(Object.isExtensible(h));verifyProperty(h,"",{value:item,writable:true,enumerable:true,configurable:true});"# = false := by kernel_rfl
theorem excluded_no_throw : admitted r#"Object.defineProperty(Object.prototype,"",{set:function(){new Test262Error();}});var item={};var h;JSON.stringify(item,function(){h=this;});assert.sameValue(typeof h,"object");assert.sameValue(Object.getPrototypeOf(h),Object.prototype);assert.sameValue(Object.getOwnPropertyNames(h).length,1);assert(Object.isExtensible(h));verifyProperty(h,"",{value:item,writable:true,enumerable:true,configurable:true});"# = false := by kernel_rfl
theorem excluded_line : admitted r#"Object.defineProperty(Object.prototype,"",{set:function(){throw
new Test262Error();}});var item={};var h;JSON.stringify(item,function(){h=this;});assert.sameValue(typeof h,"object");assert.sameValue(Object.getPrototypeOf(h),Object.prototype);assert.sameValue(Object.getOwnPropertyNames(h).length,1);assert(Object.isExtensible(h));verifyProperty(h,"",{value:item,writable:true,enumerable:true,configurable:true});"# = false := by kernel_rfl
theorem excluded_wrong_key : admitted r#"Object.defineProperty(Object.prototype,"",{set:function(){throw new Test262Error();}});var item={};var h;JSON.stringify(item,function(){h=this;});assert.sameValue(typeof h,"object");assert.sameValue(Object.getPrototypeOf(h),Object.prototype);assert.sameValue(Object.getOwnPropertyNames(h).length,1);assert(Object.isExtensible(h));verifyProperty(h,"abc",{value:item,writable:true,enumerable:true,configurable:true});"# = false := by kernel_rfl
theorem excluded_extra : admitted r#"Object.defineProperty(Object.prototype,"",{set:function(){throw new Test262Error();}});var item={};var h;JSON.stringify(item,function(){h=this;});assert.sameValue(typeof h,"object");assert.sameValue(Object.getPrototypeOf(h),Object.prototype);assert.sameValue(Object.getOwnPropertyNames(h).length,1);assert(Object.isExtensible(h));verifyProperty(h,"",{value:item,writable:true,enumerable:true,configurable:true});more();"# = false := by kernel_rfl

#print axioms JsProof.Test262.JSONReplacerHolder.Boundary.excluded_shadow
#print axioms JsProof.Test262.JSONReplacerHolder.Boundary.excluded_unbound
#print axioms JsProof.Test262.JSONReplacerHolder.Boundary.excluded_other
#print axioms JsProof.Test262.JSONReplacerHolder.Boundary.excluded_mutation
#print axioms JsProof.Test262.JSONReplacerHolder.Boundary.excluded_no_throw
#print axioms JsProof.Test262.JSONReplacerHolder.Boundary.excluded_line
#print axioms JsProof.Test262.JSONReplacerHolder.Boundary.excluded_wrong_key
#print axioms JsProof.Test262.JSONReplacerHolder.Boundary.excluded_extra

end JsProof.Test262.JSONReplacerHolder.Boundary
