import Test262RegExpSplitOvershoot
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpSplitOvershoot.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpSplitOvershoot.lexAll s | none
  let c ← RegExpSplitOvershoot.parse ts
  return RegExpSplitOvershoot.check c

theorem one_only : checked r#"var root={get constructor(){return {get [Symbol.species](){return function(){return {get lastIndex(){return 12;},set lastIndex(ignore){},exec(){return [];}};};}};}};var found=RegExp.prototype[Symbol.split].call(root,"x");assert.sameValue(found.length,1);assert.sameValue(found[0],"");assert.sameValue(found[1],"");"# = some false := by kernel_rfl
theorem unclipped : checked r#"var root={get constructor(){return {get [Symbol.species](){return function(){return {get lastIndex(){return 26;},set lastIndex(ignore){},exec(){return [];}};};}};}};var found=RegExp.prototype[Symbol.split].call(root,"yz");assert.sameValue(found.length,2);assert.sameValue(found[0],"");assert.sameValue(found[1],"yz");"# = some false := by kernel_rfl

#print axioms JsProof.Test262.RegExpSplitOvershoot.Wrong.one_only
#print axioms JsProof.Test262.RegExpSplitOvershoot.Wrong.unclipped

end JsProof.Test262.RegExpSplitOvershoot.Wrong
