import Test262StringProtocolOverride
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringProtocolOverride.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := StringProtocolOverride.lexAll s | none
  let c ← StringProtocolOverride.parse ts
  return StringProtocolOverride.check c

theorem swap : checked r#"var used=0;var re={[Symbol.match](arg){assert.sameValue(arg,"T");used++;return 9;}};assert.sameValue("T".match(re),9);assert.sameValue(used,1);var old=RegExp.prototype[Symbol.match];used=0;RegExp.prototype[Symbol.match]=function(arg){assert.sameValue(arg,"T");used++;return 4;};assert.sameValue("T".match("cat"),4);assert.sameValue(used,1);RegExp.prototype[Symbol.match]=old;"# = some true := by kernel_rfl
theorem inherit : checked r#"var used=0;var re={[Symbol.search](arg){assert.sameValue(arg,"T");used++;return 9;}};assert.sameValue("T".search(re),9);assert.sameValue(used,1);used=0;RegExp.prototype[Symbol.search]=function(arg){assert.sameValue(arg,"T");used++;return 4;};assert.sameValue("T".search("cat"),4);assert.sameValue(used,1);"# = some true := by kernel_rfl
theorem replace_args : checked r#"var used=0;var re={[Symbol.replace](arg,str){assert.sameValue(arg,"T");assert.sameValue(str,"go");used++;return 25;}};assert.sameValue("T".replace(re,"go"),25);assert.sameValue(used,1);"# = some true := by kernel_rfl
theorem array_result : checked r#"var used=0;var re={[Symbol.split](arg,limit){assert.sameValue(arg,"T");assert.sameValue(limit,2);used++;return ["red","blue"];}};assert.sameValue("T".split(re,2).join(":"),"red:blue");assert.sameValue(used,1);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.StringProtocolOverride.Ordinary.swap
#print axioms JsProof.Test262.StringProtocolOverride.Ordinary.inherit
#print axioms JsProof.Test262.StringProtocolOverride.Ordinary.replace_args
#print axioms JsProof.Test262.StringProtocolOverride.Ordinary.array_result

end JsProof.Test262.StringProtocolOverride.Ordinary
