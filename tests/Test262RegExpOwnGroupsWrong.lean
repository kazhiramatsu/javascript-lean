import Test262RegExpOwnGroups
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpOwnGroups.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpOwnGroups.lexAll s | none
  let c ← RegExpOwnGroups.parse ts
  return RegExpOwnGroups.check c

theorem length : checked r#"let hits=0;Object.defineProperty(Array.prototype,"groups",{set(){hits++;}});let output=/(?<n>p)/d.exec("p").indices;assert.sameValue(hits,0);verifyProperty(output,"groups",{writable:true,enumerable:true,configurable:true});let {groups}=/(?<__proto__>q)/d.exec("zqp").indices;assert.compareArray([1,3],groups.__proto__);assert.sameValue(null,Object.getPrototypeOf(groups));"# = some false := by kernel_rfl
theorem content : checked r#"let hits=0;Object.defineProperty(Array.prototype,"groups",{set(){hits++;}});let output=/(?<n>p)/.exec("p");assert.sameValue(hits,0);verifyProperty(output,"groups",{writable:true,enumerable:true,configurable:true});let {groups}=/(?<__proto__>q)/.exec("zqp");assert.sameValue("z",groups.__proto__);assert.sameValue(null,Object.getPrototypeOf(groups));"# = some false := by kernel_rfl
theorem setter : checked r#"let hits=0;Object.defineProperty(Array.prototype,"groups",{set(){hits++;}});let output=/(?<n>p)/.exec("p");assert.sameValue(hits,1);verifyProperty(output,"groups",{writable:true,enumerable:true,configurable:true});let {groups}=/(?<__proto__>q)/.exec("zqp");assert.sameValue("q",groups.__proto__);assert.sameValue(null,Object.getPrototypeOf(groups));"# = some false := by kernel_rfl

#print axioms JsProof.Test262.RegExpOwnGroups.Wrong.length
#print axioms JsProof.Test262.RegExpOwnGroups.Wrong.content
#print axioms JsProof.Test262.RegExpOwnGroups.Wrong.setter

end JsProof.Test262.RegExpOwnGroups.Wrong
