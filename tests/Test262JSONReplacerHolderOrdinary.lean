import Test262JSONReplacerHolder
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.JSONReplacerHolder.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := JSONReplacerHolder.lexAll s | none
  let c ← JSONReplacerHolder.parse ts
  return JSONReplacerHolder.check c

theorem captured : checked r#"Object.defineProperty(Object.prototype,"",{set:function(){throw new Test262Error();}});var item={};var h;JSON.stringify(item,function(){h=this;});assert.sameValue(typeof h,"object");assert.sameValue(Object.getPrototypeOf(h),Object.prototype);assert.sameValue(Object.getOwnPropertyNames(h).length,1);assert(Object.isExtensible(h));verifyProperty(h,"",{value:item,writable:true,enumerable:true,configurable:true});"# = some true := by kernel_rfl
theorem message : checked r#"Object.defineProperty(Object.prototype,"",{set:function(){throw new Test262Error('oops');}});var item={};var h;JSON.stringify(item,function(){h=this;});assert.sameValue(typeof h,"object");assert.sameValue(Object.getPrototypeOf(h),Object.prototype);assert.sameValue(Object.getOwnPropertyNames(h).length,1);assert(Object.isExtensible(h));verifyProperty(h,"",{value:item,writable:true,enumerable:true,configurable:true});"# = some true := by kernel_rfl

#print axioms JsProof.Test262.JSONReplacerHolder.Ordinary.captured
#print axioms JsProof.Test262.JSONReplacerHolder.Ordinary.message

end JsProof.Test262.JSONReplacerHolder.Ordinary
