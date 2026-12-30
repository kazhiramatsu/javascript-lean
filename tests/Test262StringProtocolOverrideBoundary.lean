import Test262StringProtocolOverride
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringProtocolOverride.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := StringProtocolOverride.lexAll s | return false
  return (StringProtocolOverride.parse ts).isSome

theorem excluded_capture : admitted r#"var used=0;var re={[Symbol.match](used){assert.sameValue(used,"T");used++;return 9;}};assert.sameValue("T".match(re),9);assert.sameValue(used,1);var old=RegExp.prototype[Symbol.match];used=0;RegExp.prototype[Symbol.match]=function(arg){assert.sameValue(arg,"T");used++;return 4;};assert.sameValue("T".match("cat"),4);assert.sameValue(used,1);RegExp.prototype[Symbol.match]=old;"# = false := by kernel_rfl
theorem excluded_receiver : admitted r#"var used=0;var re={[Symbol.replace](arg,str){assert.sameValue(arg,"T");assert.sameValue(str,"go");used++;return 25;}};assert.sameValue("T".replace(null,"go"),25);assert.sameValue(used,1);"# = false := by kernel_rfl
theorem excluded_wrong_key : admitted r#"var used=0;var re={[Symbol.search](arg){assert.sameValue(arg,"T");used++;return 9;}};assert.sameValue("T".match(re),9);assert.sameValue(used,1);var old=RegExp.prototype[Symbol.match];used=0;RegExp.prototype[Symbol.match]=function(arg){assert.sameValue(arg,"T");used++;return 4;};assert.sameValue("T".match("cat"),4);assert.sameValue(used,1);RegExp.prototype[Symbol.match]=old;"# = false := by kernel_rfl
theorem excluded_setter : admitted r#"var used=0;var re={[Symbol.match](arg){assert.sameValue(arg,"T");used++;return 9;}};assert.sameValue("T".match(re),9);assert.sameValue(used,1);var old=RegExp.prototype[Symbol.match];used=0;RegExp.prototype[Symbol.match]=new Function(arg){assert.sameValue(arg,"T");used++;return 4;};assert.sameValue("T".match("cat"),4);assert.sameValue(used,1);RegExp.prototype[Symbol.match]=old;"# = false := by kernel_rfl
theorem excluded_extra : admitted r#"var used=0;var re={[Symbol.match](arg){assert.sameValue(arg,"T");used++;return 9;}};assert.sameValue("T".match(re),9);assert.sameValue(used,1);var old=RegExp.prototype[Symbol.match];used=0;RegExp.prototype[Symbol.match]=function(arg){assert.sameValue(arg,"T");used++;return 4;};assert.sameValue("T".match("cat"),4);assert.sameValue(used,1);RegExp.prototype[Symbol.match]=old;used=1;"# = false := by kernel_rfl
theorem excluded_unsafe_regex : admitted r#"var used=0;var re={[Symbol.match](arg){assert.sameValue(arg,"T");used++;return 9;}};assert.sameValue("T".match(re),9);assert.sameValue(used,1);var old=RegExp.prototype[Symbol.match];used=0;RegExp.prototype[Symbol.match]=function(arg){assert.sameValue(arg,"T");used++;return 4;};assert.sameValue("T".match("("),4);assert.sameValue(used,1);RegExp.prototype[Symbol.match]=old;"# = false := by kernel_rfl
theorem excluded_newline : admitted r#"var used=0;var re={[Symbol.replace](arg,str){assert.sameValue(arg,"T");assert.sameValue(str,"go");used++;return
25;}};assert.sameValue("T".replace(re,"go"),25);assert.sameValue(used,1);"# = false := by kernel_rfl
theorem excluded_wrong_restore : admitted r#"var used=0;var re={[Symbol.match](arg){assert.sameValue(arg,"T");used++;return 9;}};assert.sameValue("T".match(re),9);assert.sameValue(used,1);var old=RegExp.prototype[Symbol.match];used=0;RegExp.prototype[Symbol.match]=function(arg){assert.sameValue(arg,"T");used++;return 4;};assert.sameValue("T".match("cat"),4);assert.sameValue(used,1);RegExp.prototype[Symbol.match ]=re;"# = false := by kernel_rfl
theorem excluded_missing_restore : admitted r#"var used=0;var re={[Symbol.match](arg){assert.sameValue(arg,"T");used++;return 9;}};assert.sameValue("T".match(re),9);assert.sameValue(used,1);var old=RegExp.prototype[Symbol.match];used=0;RegExp.prototype[Symbol.match]=function(arg){assert.sameValue(arg,"T");used++;return 4;};assert.sameValue("T".match("cat"),4);assert.sameValue(used,1);"# = false := by kernel_rfl
theorem excluded_other_assertion : admitted r#"var used=0;var re={[Symbol.split](arg,limit){assert.sameValue(arg,"T");assert.sameValue(arg,2);used++;return ["red","blue"];}};assert.sameValue("T".split(re,2).join(":"),"red:blue");assert.sameValue(used,1);"# = false := by kernel_rfl

#print axioms JsProof.Test262.StringProtocolOverride.Boundary.excluded_capture
#print axioms JsProof.Test262.StringProtocolOverride.Boundary.excluded_receiver
#print axioms JsProof.Test262.StringProtocolOverride.Boundary.excluded_wrong_key
#print axioms JsProof.Test262.StringProtocolOverride.Boundary.excluded_setter
#print axioms JsProof.Test262.StringProtocolOverride.Boundary.excluded_extra
#print axioms JsProof.Test262.StringProtocolOverride.Boundary.excluded_unsafe_regex
#print axioms JsProof.Test262.StringProtocolOverride.Boundary.excluded_newline
#print axioms JsProof.Test262.StringProtocolOverride.Boundary.excluded_wrong_restore
#print axioms JsProof.Test262.StringProtocolOverride.Boundary.excluded_missing_restore
#print axioms JsProof.Test262.StringProtocolOverride.Boundary.excluded_other_assertion

end JsProof.Test262.StringProtocolOverride.Boundary
