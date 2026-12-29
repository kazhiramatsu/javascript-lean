import Test262JSONReplacerHolder
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.JSONReplacerHolder.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := JSONReplacerHolder.lexAll s | none
  let c ← JSONReplacerHolder.parse ts
  return JSONReplacerHolder.check c

theorem tag : checked r#"Object.defineProperty(Object.prototype,"",{set:function(){throw new Test262Error();}});var item={};var h;JSON.stringify(item,function(){h=this;});assert.sameValue(typeof h,"string");assert.sameValue(Object.getPrototypeOf(h),Object.prototype);assert.sameValue(Object.getOwnPropertyNames(h).length,1);assert(Object.isExtensible(h));verifyProperty(h,"",{value:item,writable:true,enumerable:true,configurable:true});"# = some false := by kernel_rfl
theorem count : checked r#"Object.defineProperty(Object.prototype,"",{set:function(){throw new Test262Error();}});var item={};var h;JSON.stringify(item,function(){h=this;});assert.sameValue(typeof h,"object");assert.sameValue(Object.getPrototypeOf(h),Object.prototype);assert.sameValue(Object.getOwnPropertyNames(h).length,2);assert(Object.isExtensible(h));verifyProperty(h,"",{value:item,writable:true,enumerable:true,configurable:true});"# = some false := by kernel_rfl
theorem locked : checked r#"Object.defineProperty(Object.prototype,"",{set:function(){throw new Test262Error();}});var item={};var h;JSON.stringify(item,function(){h=this;});assert.sameValue(typeof h,"object");assert.sameValue(Object.getPrototypeOf(h),Object.prototype);assert.sameValue(Object.getOwnPropertyNames(h).length,1);assert(Object.isExtensible(h));verifyProperty(h,"",{value:item,writable:true,enumerable:true,configurable:false});"# = some false := by kernel_rfl

#print axioms JsProof.Test262.JSONReplacerHolder.Wrong.tag
#print axioms JsProof.Test262.JSONReplacerHolder.Wrong.count
#print axioms JsProof.Test262.JSONReplacerHolder.Wrong.locked

end JsProof.Test262.JSONReplacerHolder.Wrong
