import Test262RegExpSplitOvershoot
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpSplitOvershoot.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpSplitOvershoot.lexAll s | none
  let c ← RegExpSplitOvershoot.parse ts
  return RegExpSplitOvershoot.check c

theorem far : checked r#"var root={get constructor(){return {get [Symbol.species](){return function(){return {get lastIndex(){return 17;},set lastIndex(ignore){},exec(){return [];}};};}};}};var found=RegExp.prototype[Symbol.split].call(root,"vux");;assert.sameValue(found.length,2);assert.sameValue(found[0],"");assert.sameValue(found[1],"");"# = some true := by kernel_rfl
theorem at_edge : checked r#"var root={get constructor(){return {get [Symbol.species](){return function(){return {get lastIndex(){return 2;},set lastIndex(ignore){},exec(){return [];}};};}};}};var found=RegExp.prototype[Symbol.split].call(root,"mn");assert.sameValue(found.length,2);assert.sameValue(found[0],"");assert.sameValue(found[1],"");"# = some true := by kernel_rfl
theorem pair : checked r#"var root={get constructor(){return {get [Symbol.species](){return function(){return {get lastIndex(){return 2;},set lastIndex(ignore){},exec(){return [];}};};}};}};var found=RegExp.prototype[Symbol.split].call(root,"🌷");assert.sameValue(found.length,2);assert.sameValue(found[0],"");assert.sameValue(found[1],"");"# = some true := by kernel_rfl

#print axioms JsProof.Test262.RegExpSplitOvershoot.Ordinary.far
#print axioms JsProof.Test262.RegExpSplitOvershoot.Ordinary.at_edge
#print axioms JsProof.Test262.RegExpSplitOvershoot.Ordinary.pair

end JsProof.Test262.RegExpSplitOvershoot.Ordinary
