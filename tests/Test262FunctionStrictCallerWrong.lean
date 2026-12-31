import Test262FunctionStrictCaller
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.FunctionStrictCaller.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := FunctionStrictCaller.lexAll s | none
  let c ← FunctionStrictCaller.parse ts
  return FunctionStrictCaller.check c

theorem bad_get : checked r#"function bar(){'use strict';return 7;}assert.throws(RangeError,function barCaller(){bar.caller;});
function baz(){'use strict';}assert.throws(TypeError,function bazCaller(){baz.arguments;});"# = some false := by kernel_rfl
theorem bad_put : checked r#"function bar(){'use strict';return 7;}assert.throws(RangeError,function barCaller(){bar.arguments=undefined;});
function baz(){'use strict';}assert.throws(TypeError,function bazCaller(){baz.arguments;});"# = some false := by kernel_rfl
theorem bad_end : checked r#"function bar(){'use strict';return 7;}assert.throws(TypeError,function barCaller(){bar.caller=undefined;});
function baz(){'use strict';}assert.throws(RangeError,function bazCaller(){baz.arguments=undefined;});"# = some false := by kernel_rfl
theorem bad_argument : checked r#"function bar(){'use strict';return 7;}assert.throws(TypeError,function barCaller(){bar.arguments;});
function baz(){'use strict';}assert.throws(RangeError,function bazCaller(){baz.caller;});"# = some false := by kernel_rfl

#print axioms JsProof.Test262.FunctionStrictCaller.Wrong.bad_get
#print axioms JsProof.Test262.FunctionStrictCaller.Wrong.bad_put
#print axioms JsProof.Test262.FunctionStrictCaller.Wrong.bad_end
#print axioms JsProof.Test262.FunctionStrictCaller.Wrong.bad_argument

end JsProof.Test262.FunctionStrictCaller.Wrong
