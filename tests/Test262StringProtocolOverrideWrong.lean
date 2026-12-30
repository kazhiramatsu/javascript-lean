import Test262StringProtocolOverride
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringProtocolOverride.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := StringProtocolOverride.lexAll s | none
  let c ← StringProtocolOverride.parse ts
  return StringProtocolOverride.check c

theorem wrong_this_arg : checked r#"var used=0;var re={[Symbol.match](arg){assert.sameValue(arg,"Y");used++;return 9;}};assert.sameValue("T".match(re),9);assert.sameValue(used,1);var old=RegExp.prototype[Symbol.match];used=0;RegExp.prototype[Symbol.match]=function(arg){assert.sameValue(arg,"T");used++;return 4;};assert.sameValue("T".match("cat"),4);assert.sameValue(used,1);RegExp.prototype[Symbol.match]=old;"# = some false := by kernel_rfl
theorem wrong_limit : checked r#"var used=0;var re={[Symbol.split](arg,limit){assert.sameValue(arg,"T");assert.sameValue(limit,7);used++;return ["red","blue"];}};assert.sameValue("T".split(re,2).join(":"),"red:blue");assert.sameValue(used,1);"# = some false := by kernel_rfl
theorem wrong_join : checked r#"var used=0;var re={[Symbol.split](arg,limit){assert.sameValue(arg,"T");assert.sameValue(limit,2);used++;return ["red","blue"];}};assert.sameValue("T".split(re,2).join(":"),"red,blue");assert.sameValue(used,1);"# = some false := by kernel_rfl
theorem wrong_count : checked r#"var used=0;var re={[Symbol.search](arg){assert.sameValue(arg,"T");used++;return 9;}};assert.sameValue("T".search(re),9);assert.sameValue(used,2);used=0;RegExp.prototype[Symbol.search]=function(arg){assert.sameValue(arg,"T");used++;return 4;};assert.sameValue("T".search("cat"),4);assert.sameValue(used,1);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.StringProtocolOverride.Wrong.wrong_this_arg
#print axioms JsProof.Test262.StringProtocolOverride.Wrong.wrong_limit
#print axioms JsProof.Test262.StringProtocolOverride.Wrong.wrong_join
#print axioms JsProof.Test262.StringProtocolOverride.Wrong.wrong_count

end JsProof.Test262.StringProtocolOverride.Wrong
