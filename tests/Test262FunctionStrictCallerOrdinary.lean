import Test262FunctionStrictCaller
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.FunctionStrictCaller.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := FunctionStrictCaller.lexAll s | none
  let c ← FunctionStrictCaller.parse ts
  return FunctionStrictCaller.check c

theorem caller_then_arguments : checked r#"function bar(){'use strict';return 7;}assert.throws(TypeError,function barCaller(){bar.caller;});
function baz(){'use strict';}assert.throws(TypeError,function bazCaller(){baz.arguments;});"# = some true := by kernel_rfl
theorem arguments_then_caller : checked r#"function bar(){'use strict';return 7;}assert.throws(TypeError,function barCaller(){bar.arguments;});
function baz(){'use strict';}assert.throws(TypeError,function bazCaller(){baz.caller;});"# = some true := by kernel_rfl
theorem writes : checked r#"function bar(){'use strict';return 7;}assert.throws(TypeError,function barCaller(){bar.caller=undefined;});
function baz(){'use strict';}assert.throws(TypeError,function bazCaller(){baz.arguments=undefined;});"# = some true := by kernel_rfl
theorem mixed_reads : checked r#"function bar(){'use strict';return 7;}assert.throws(TypeError,function barCaller(){bar.caller;});
function baz(){'use strict';}assert.throws(TypeError,function bazCaller(){baz.arguments=undefined;});"# = some true := by kernel_rfl
theorem mixed_writes : checked r#"function bar(){'use strict';return 7;}assert.throws(TypeError,function barCaller(){bar.arguments=undefined;});
function baz(){'use strict';}assert.throws(TypeError,function bazCaller(){baz.arguments;});"# = some true := by kernel_rfl

#print axioms JsProof.Test262.FunctionStrictCaller.Ordinary.caller_then_arguments
#print axioms JsProof.Test262.FunctionStrictCaller.Ordinary.arguments_then_caller
#print axioms JsProof.Test262.FunctionStrictCaller.Ordinary.writes
#print axioms JsProof.Test262.FunctionStrictCaller.Ordinary.mixed_reads
#print axioms JsProof.Test262.FunctionStrictCaller.Ordinary.mixed_writes

end JsProof.Test262.FunctionStrictCaller.Ordinary
