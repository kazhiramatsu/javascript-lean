import Test262RegExpOwnGroups
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpOwnGroups.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := RegExpOwnGroups.lexAll s | return false
  return (RegExpOwnGroups.parse ts).isSome

theorem excluded_scope : admitted r#"let hits=0;Object.defineProperty(Array.prototype,"groups",{set(){hits++;}});let output=/(?<n>p)/d.exec("p").indices;assert.sameValue(hits,0);verifyProperty(output,"groups",{writable:true,enumerable:true,configurable:true});let {groups:hits}=/(?<__proto__>q)/d.exec("zqp").indices;assert.compareArray([1,2],groups.__proto__);assert.sameValue(null,Object.getPrototypeOf(groups));"# = false := by kernel_rfl
theorem excluded_unbound : admitted r#"let hits=0;Object.defineProperty(Array.prototype,"groups",{set(){hits++;}});let output=/(?<n>p)/d.exec("p").indices;assert.sameValue(hits,0);verifyProperty(output,"groups",{writable:true,enumerable:true,configurable:true});let {groups}=/(?<__proto__>q)/d.exec("zqp").indices;assert.compareArray([1,2],groups.__proto__);assert.sameValue(null,Object.getPrototypeOf(unknown));"# = false := by kernel_rfl
theorem excluded_inherited : admitted r#"let hits=0;Object.defineProperty(Array.prototype,"groups",{set(){hits++;}});let output=/(?<n>p)/d.exec("p").indices;assert.sameValue(hits,0);verifyProperty(output,"groups",{writable:true,enumerable:true,configurable:true});let {groups}=/(?<__proto__>q)/d.exec("zqp").indices;assert.compareArray([1,2],groups.__proto__);assert.sameValue(Object.prototype,Object.getPrototypeOf(groups));"# = false := by kernel_rfl
theorem excluded_extra : admitted r#"let hits=0;Object.defineProperty(Array.prototype,"groups",{set(){hits++;}});let output=/(?<n>p)/.exec("p");assert.sameValue(hits,0);verifyProperty(output,"groups",{writable:true,enumerable:true,configurable:true});let {groups}=/(?<__proto__>q)/.exec("zqp");assert.sameValue("q",groups.__proto__);assert.sameValue(null,Object.getPrototypeOf(groups));f();"# = false := by kernel_rfl
theorem excluded_wrong_path : admitted r#"let hits=0;Object.defineProperty(Array.prototype,"groups",{set(){hits++;}});let output=/(?<n>p)/d.exec("p");assert.sameValue(hits,0);verifyProperty(output,"groups",{writable:true,enumerable:true,configurable:true});let {groups}=/(?<__proto__>q)/d.exec("zqp");assert.compareArray([1,2],groups.__proto__);assert.sameValue(null,Object.getPrototypeOf(groups));"# = false := by kernel_rfl
theorem excluded_postfix : admitted r#"let hits=0;Object.defineProperty(Array.prototype,"groups",{set(){hits
++;}});let output=/(?<n>p)/.exec("p");assert.sameValue(hits,0);verifyProperty(output,"groups",{writable:true,enumerable:true,configurable:true});let {groups}=/(?<__proto__>q)/.exec("zqp");assert.sameValue("q",groups.__proto__);assert.sameValue(null,Object.getPrototypeOf(groups));"# = false := by kernel_rfl

#print axioms JsProof.Test262.RegExpOwnGroups.Boundary.excluded_scope
#print axioms JsProof.Test262.RegExpOwnGroups.Boundary.excluded_unbound
#print axioms JsProof.Test262.RegExpOwnGroups.Boundary.excluded_inherited
#print axioms JsProof.Test262.RegExpOwnGroups.Boundary.excluded_extra
#print axioms JsProof.Test262.RegExpOwnGroups.Boundary.excluded_wrong_path
#print axioms JsProof.Test262.RegExpOwnGroups.Boundary.excluded_postfix

end JsProof.Test262.RegExpOwnGroups.Boundary
