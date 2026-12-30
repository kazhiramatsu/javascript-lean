import Test262RegExpOwnGroups
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpOwnGroups.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpOwnGroups.lexAll s | none
  let c ← RegExpOwnGroups.parse ts
  return RegExpOwnGroups.check c

theorem index_magic : checked r#"let hits=0;Object.defineProperty(Array.prototype,"groups",{set(){hits++;}});let output=/(?<n>p)/d.exec("p").indices;assert.sameValue(hits,0);verifyProperty(output,"groups",{writable:true,enumerable:true,configurable:true});let {groups}=/(?<__proto__>q)/d.exec("zqp").indices;assert.compareArray([1,2],groups.__proto__);assert.sameValue(null,Object.getPrototypeOf(groups));"# = some true := by kernel_rfl
theorem text_magic : checked r#"let hits=0;Object.defineProperty(Array.prototype,"groups",{set(){hits++;}});let output=/(?<n>p)/.exec("p");assert.sameValue(hits,0);verifyProperty(output,"groups",{writable:true,enumerable:true,configurable:true});let {groups}=/(?<__proto__>q)/.exec("zqp");assert.sameValue("q",groups.__proto__);assert.sameValue(null,Object.getPrototypeOf(groups));"# = some true := by kernel_rfl
theorem renamed : checked r#"let hits=0;Object.defineProperty(Array.prototype,"groups",{set(){hits++;}});let output=/(?<n>p)/.exec("p");assert.sameValue(hits,0);verifyProperty(output,"groups",{writable:true,enumerable:true,configurable:true});let {groups:mapping}=/(?<value>q)/.exec("zqp");assert.sameValue("q",mapping.value);assert.sameValue(null,Object.getPrototypeOf(mapping));"# = some true := by kernel_rfl
theorem unicode : checked r#"let hits=0;Object.defineProperty(Array.prototype,"groups",{set(){hits++;}});let output=/(?<n>p)/d.exec("p").indices;assert.sameValue(hits,0);verifyProperty(output,"groups",{writable:true,enumerable:true,configurable:true});let {groups:pair}=/(?<slot>.{2})/du.exec("p\uD800\uDC00").indices;assert.compareArray([0,3],pair.slot);assert.sameValue(null,Object.getPrototypeOf(pair));"# = some true := by kernel_rfl

#print axioms JsProof.Test262.RegExpOwnGroups.Ordinary.index_magic
#print axioms JsProof.Test262.RegExpOwnGroups.Ordinary.text_magic
#print axioms JsProof.Test262.RegExpOwnGroups.Ordinary.renamed
#print axioms JsProof.Test262.RegExpOwnGroups.Ordinary.unicode

end JsProof.Test262.RegExpOwnGroups.Ordinary
