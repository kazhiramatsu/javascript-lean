import Test262ArgumentCallee
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.ArgumentCallee.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := ArgumentCallee.lexAll s | return false
  return (ArgumentCallee.parse ts).isSome

theorem excluded_restricted : admitted r#"function bar(){'use strict';return /*
*/ arguments;}assert.sameValue(bar().caller,undefined);assert.throws(TypeError,function barCallee(){bar().callee;});function baz(){return /*plain*/ arguments;}assert.sameValue(baz().callee,baz);"# = false := by kernel_rfl
theorem excluded_escaped : admitted r#"function bar(){'use\x20strict';return /*plain*/ arguments;}assert.sameValue(bar().caller,undefined);assert.throws(TypeError,function barCallee(){bar().callee;});function baz(){return /*plain*/ arguments;}assert.sameValue(baz().callee,baz);"# = false := by kernel_rfl
theorem excluded_directive : admitted r#"function bar(){return /*plain*/ arguments;}assert.sameValue(bar().caller,undefined);assert.throws(TypeError,function barCallee(){bar().callee;});function baz(){return /*plain*/ arguments;}assert.sameValue(baz().callee,baz);"# = false := by kernel_rfl
theorem excluded_missing : admitted r#"function bar(){'use strict';return /*plain*/ arguments;}assert.sameValue(bar().caller,undefined);assert.throws(TypeError,function barCallee(){bar().caller;});function baz(){return /*plain*/ arguments;}assert.sameValue(baz().callee,baz);"# = false := by kernel_rfl
theorem excluded_misread : admitted r#"function bar(){'use strict';return /*plain*/ arguments;}assert.sameValue(bar().caller,undefined);assert.throws(TypeError,function barCallee(){bar().callee;});function baz(){return /*plain*/ arguments;}assert.sameValue(baz().callee,baz);function strictMode(){'use strict';return /*plain*/ arguments;}var canonicalTTE=Object.getOwnPropertyDescriptor(strictMode(),'callee').get;var args=strictMode();var argsCaller=Object.getOwnPropertyDescriptor(args,'caller');assert.sameValue(argsCaller,undefined);var argsCallee=Object.getOwnPropertyDescriptor(args,'callee');assert.sameValue('get' in argsCallee,true);assert.sameValue('set' in argsCallee,true);assert.sameValue(argsCallee.value,canonicalTTE);assert.sameValue(argsCallee.set,canonicalTTE);"# = false := by kernel_rfl
theorem excluded_different : admitted r#"function bar(){'use strict';return /*plain*/ arguments;}assert.sameValue(bar().caller,undefined);assert.throws(TypeError,function barCallee(){bar().callee;});function baz(){return /*plain*/ arguments;}assert.sameValue(baz().callee,baz);function strictMode(){'use strict';return /*plain*/ arguments;}var canonicalTTE=Object.getOwnPropertyDescriptor(strictMode(),'callee').get;var args=baz();var argsCaller=Object.getOwnPropertyDescriptor(args,'caller');assert.sameValue(argsCaller,undefined);var argsCallee=Object.getOwnPropertyDescriptor(args,'callee');assert.sameValue('get' in argsCallee,true);assert.sameValue('set' in argsCallee,true);assert.sameValue(argsCallee.get,canonicalTTE);assert.sameValue(argsCallee.set,canonicalTTE);"# = false := by kernel_rfl
theorem excluded_trailing : admitted r#"function bar(){'use strict';return /*plain*/ arguments;}assert.sameValue(bar().caller,undefined);assert.throws(TypeError,function barCallee(){bar().callee;});function baz(){return /*plain*/ arguments;}assert.sameValue(baz().callee,baz);bar();"# = false := by kernel_rfl

#print axioms JsProof.Test262.ArgumentCallee.Boundary.excluded_restricted
#print axioms JsProof.Test262.ArgumentCallee.Boundary.excluded_escaped
#print axioms JsProof.Test262.ArgumentCallee.Boundary.excluded_directive
#print axioms JsProof.Test262.ArgumentCallee.Boundary.excluded_missing
#print axioms JsProof.Test262.ArgumentCallee.Boundary.excluded_misread
#print axioms JsProof.Test262.ArgumentCallee.Boundary.excluded_different
#print axioms JsProof.Test262.ArgumentCallee.Boundary.excluded_trailing

end JsProof.Test262.ArgumentCallee.Boundary
