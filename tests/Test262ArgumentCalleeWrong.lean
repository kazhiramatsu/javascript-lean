import Test262ArgumentCallee
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.ArgumentCallee.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := ArgumentCallee.lexAll s | none
  let c ← ArgumentCallee.parse ts
  return ArgumentCallee.check c

theorem null_caller : checked r#"function bar(){'use strict';return /*plain*/ arguments;}assert.sameValue(bar().caller,null);assert.throws(TypeError,function barCallee(){bar().callee;});function baz(){return /*plain*/ arguments;}assert.sameValue(baz().callee,baz);"# = some false := by kernel_rfl
theorem wrong_error : checked r#"function bar(){'use strict';return /*plain*/ arguments;}assert.sameValue(bar().caller,undefined);assert.throws(RangeError,function barCallee(){bar().callee;});function baz(){return /*plain*/ arguments;}assert.sameValue(baz().callee,baz);"# = some false := by kernel_rfl
theorem wrong_fn : checked r#"function bar(){'use strict';return /*plain*/ arguments;}assert.sameValue(bar().caller,undefined);assert.throws(TypeError,function barCallee(){bar().callee;});function baz(){return /*plain*/ arguments;}assert.sameValue(baz().callee,bar);"# = some false := by kernel_rfl
theorem absent_getter : checked r#"function bar(){'use strict';return /*plain*/ arguments;}assert.sameValue(bar().caller,undefined);assert.throws(TypeError,function barCallee(){bar().callee;});function baz(){return /*plain*/ arguments;}assert.sameValue(baz().callee,baz);function strictMode(){'use strict';return /*plain*/ arguments;}var canonicalTTE=Object.getOwnPropertyDescriptor(strictMode(),'callee').get;var args=strictMode();var argsCaller=Object.getOwnPropertyDescriptor(args,'caller');assert.sameValue(argsCaller,undefined);var argsCallee=Object.getOwnPropertyDescriptor(args,'callee');assert.sameValue('get' in argsCallee,false);assert.sameValue('set' in argsCallee,true);assert.sameValue(argsCallee.get,canonicalTTE);assert.sameValue(argsCallee.set,canonicalTTE);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.ArgumentCallee.Wrong.null_caller
#print axioms JsProof.Test262.ArgumentCallee.Wrong.wrong_error
#print axioms JsProof.Test262.ArgumentCallee.Wrong.wrong_fn
#print axioms JsProof.Test262.ArgumentCallee.Wrong.absent_getter

end JsProof.Test262.ArgumentCallee.Wrong
