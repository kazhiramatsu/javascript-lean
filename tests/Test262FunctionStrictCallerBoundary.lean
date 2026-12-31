import Test262FunctionStrictCaller
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.FunctionStrictCaller.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := FunctionStrictCaller.lexAll s | return false
  return (FunctionStrictCaller.parse ts).isSome

theorem excluded_not_strict : admitted r#"function bar(){return 7;}assert.throws(TypeError,function barCaller(){bar.caller;});
function baz(){'use strict';}assert.throws(TypeError,function bazCaller(){baz.arguments;});"# = false := by kernel_rfl
theorem excluded_directive : admitted r#"function bar(){'USE STRICT';return 7;}assert.throws(TypeError,function barCaller(){bar.caller;});
function baz(){'use strict';}assert.throws(TypeError,function bazCaller(){baz.arguments;});"# = false := by kernel_rfl
theorem excluded_missing : admitted r#"function bar(){'use strict';return 7;}assert.throws(TypeError,function barCaller(){bar.arg;});
function baz(){'use strict';}assert.throws(TypeError,function bazCaller(){baz.arguments;});"# = false := by kernel_rfl
theorem excluded_other : admitted r#"function bar(){'use strict';return 7;}assert.throws(TypeError,function barCaller(){bar.caller;});
function baz(){'use strict';}assert.throws(TypeError,function bazCaller(){bar.arguments;});"# = false := by kernel_rfl
theorem excluded_method : admitted r#"function bar(){'use strict';return 7;}assert.throws(TypeError,function bar(){bar.caller;});
function baz(){'use strict';}assert.throws(TypeError,function bazCaller(){baz.arguments;});"# = false := by kernel_rfl
theorem excluded_value : admitted r#"function bar(){'use strict';return 7;}assert.throws(TypeError,function barCaller(){bar.caller=false;});
function baz(){'use strict';}assert.throws(TypeError,function bazCaller(){baz.arguments;});"# = false := by kernel_rfl
theorem excluded_argument : admitted r#"function bar(){'use strict';return 7;}assert.throws(TypeError,function barCaller(x){bar.caller;});
function baz(){'use strict';}assert.throws(TypeError,function bazCaller(){baz.arguments;});"# = false := by kernel_rfl
theorem excluded_receiver : admitted r#"function bar(){'use strict';return 7;}assert.throws(TypeError,function barCaller(){bar().caller;});
function baz(){'use strict';}assert.throws(TypeError,function bazCaller(){baz.arguments;});"# = false := by kernel_rfl
theorem excluded_escape : admitted r#"function bar(){'use str\x69ct';return 7;}assert.throws(TypeError,function barCaller(){bar.caller;});
function baz(){'use strict';}assert.throws(TypeError,function bazCaller(){baz.arguments;});"# = false := by kernel_rfl
theorem excluded_terminator : admitted r#"function bar(){'use strict';return
7;}assert.throws(TypeError,function barCaller(){bar.caller;});
function baz(){'use strict';}assert.throws(TypeError,function bazCaller(){baz.arguments;});"# = false := by kernel_rfl
theorem excluded_suffix : admitted r#"function bar(){'use strict';return 7;}assert.throws(TypeError,function barCaller(){bar.caller;});
function baz(){'use strict';}assert.throws(TypeError,function bazCaller(){baz.arguments;});0;"# = false := by kernel_rfl
theorem excluded_computed : admitted r#"function bar(){'use strict';return 7;}assert.throws(TypeError,function barCaller(){bar['caller'];});
function baz(){'use strict';}assert.throws(TypeError,function bazCaller(){baz.arguments;});"# = false := by kernel_rfl

#print axioms JsProof.Test262.FunctionStrictCaller.Boundary.excluded_not_strict
#print axioms JsProof.Test262.FunctionStrictCaller.Boundary.excluded_directive
#print axioms JsProof.Test262.FunctionStrictCaller.Boundary.excluded_missing
#print axioms JsProof.Test262.FunctionStrictCaller.Boundary.excluded_other
#print axioms JsProof.Test262.FunctionStrictCaller.Boundary.excluded_method
#print axioms JsProof.Test262.FunctionStrictCaller.Boundary.excluded_value
#print axioms JsProof.Test262.FunctionStrictCaller.Boundary.excluded_argument
#print axioms JsProof.Test262.FunctionStrictCaller.Boundary.excluded_receiver
#print axioms JsProof.Test262.FunctionStrictCaller.Boundary.excluded_escape
#print axioms JsProof.Test262.FunctionStrictCaller.Boundary.excluded_terminator
#print axioms JsProof.Test262.FunctionStrictCaller.Boundary.excluded_suffix
#print axioms JsProof.Test262.FunctionStrictCaller.Boundary.excluded_computed

end JsProof.Test262.FunctionStrictCaller.Boundary
