import Test262ArgumentCallee
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.ArgumentCallee.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := ArgumentCallee.lexAll s | none
  let c ← ArgumentCallee.parse ts
  return ArgumentCallee.check c

theorem same_realm : checked r#"function bar(){'use strict';return /*plain*/ arguments;}assert.sameValue(bar().caller,undefined);assert.throws(TypeError,function barCallee(){bar().callee;});function baz(){return /*plain*/ arguments;}assert.sameValue(baz().callee,baz);"# = some true := by kernel_rfl
theorem double_entry : checked r#"function bar(){'use strict';return /*plain*/ arguments;}assert.sameValue(bar().caller,undefined);assert.throws(TypeError,function barCallee(){bar().callee;});function baz(){return /*plain*/ arguments;}assert.sameValue(baz().callee,baz);function strictMode(){'use strict';return /*plain*/ arguments;}var canonicalTTE=Object.getOwnPropertyDescriptor(strictMode(),'callee').get;var args=strictMode();var argsCaller=Object.getOwnPropertyDescriptor(args,'caller');assert.sameValue(argsCaller,undefined);var argsCallee=Object.getOwnPropertyDescriptor(args,'callee');assert.sameValue('get' in argsCallee,true);assert.sameValue('set' in argsCallee,true);assert.sameValue(argsCallee.get,canonicalTTE);assert.sameValue(argsCallee.set,canonicalTTE);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.ArgumentCallee.Ordinary.same_realm
#print axioms JsProof.Test262.ArgumentCallee.Ordinary.double_entry

end JsProof.Test262.ArgumentCallee.Ordinary
