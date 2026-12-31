import Test262FunctionEvalWithParam
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.FunctionEvalWithParam.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := FunctionEvalWithParam.lexAll s | return false
  return (FunctionEvalWithParam.parse ts).isSome

theorem excluded_callee : admitted r#"function f(a=(0,eval)(`function g(){'use strict';return this;}with({}){g()}`)){return a;}assert.sameValue(f(),undefined);"# = false := by kernel_rfl
theorem excluded_param : admitted r#"function f(a=eval(`function a(){'use strict';return this;}with({}){g()}`)){return a;}assert.sameValue(f(),undefined);"# = false := by kernel_rfl
theorem excluded_returns : admitted r#"function f(a=eval(`function g(){'use strict';return/*
*/this;}with({}){g()}`)){return a;}assert.sameValue(f(),undefined);"# = false := by kernel_rfl
theorem excluded_target : admitted r#"function f(a=eval(`function g(){'use strict';return this;}with({}){this.g()}`)){return a;}assert.sameValue(f(),undefined);"# = false := by kernel_rfl
theorem excluded_extra : admitted r#"function f(a=eval(`function g(){'use strict';return this;}with({}){g();0;}`)){return a;}assert.sameValue(f(),undefined);"# = false := by kernel_rfl
theorem excluded_arg : admitted r#"function f(a=eval(`function g(){'use strict';return this;}with({}){g()}`)){return a;}assert.sameValue(f(9),undefined);"# = false := by kernel_rfl
theorem excluded_variable : admitted r#"function f(a=eval(`function g(){'use strict';return this;}with({}){g()}`)){return
 a;}assert.sameValue(f(),undefined);"# = false := by kernel_rfl
theorem excluded_body : admitted r#"function f(a=eval(`function g(){'use strict';return this;}with({}){g()}`)){var a;return a;}assert.sameValue(f(),undefined);"# = false := by kernel_rfl
theorem excluded_substituted : admitted r#"function f(a=eval(`function g(){'use strict';return this;}with({}){g(${1})}`)){return a;}assert.sameValue(f(),undefined);"# = false := by kernel_rfl
theorem excluded_added : admitted r#"function f(a=eval(`function g(){'use strict';return this;}with({}){g()}`)){return a;}assert.sameValue(f(),undefined);0;"# = false := by kernel_rfl
theorem excluded_comments : admitted r#"function f(a=eval(`function g(){'use strict';/**/return null;}with({}){g()}`)){return a;}assert.sameValue(f(),undefined);"# = false := by kernel_rfl
theorem excluded_capture : admitted r#"function f(a=eval(`function eval(){'use strict';return this;}with({}){g()}`)){return a;}assert.sameValue(f(),undefined);"# = false := by kernel_rfl

#print axioms JsProof.Test262.FunctionEvalWithParam.Boundary.excluded_callee
#print axioms JsProof.Test262.FunctionEvalWithParam.Boundary.excluded_param
#print axioms JsProof.Test262.FunctionEvalWithParam.Boundary.excluded_returns
#print axioms JsProof.Test262.FunctionEvalWithParam.Boundary.excluded_target
#print axioms JsProof.Test262.FunctionEvalWithParam.Boundary.excluded_extra
#print axioms JsProof.Test262.FunctionEvalWithParam.Boundary.excluded_arg
#print axioms JsProof.Test262.FunctionEvalWithParam.Boundary.excluded_variable
#print axioms JsProof.Test262.FunctionEvalWithParam.Boundary.excluded_body
#print axioms JsProof.Test262.FunctionEvalWithParam.Boundary.excluded_substituted
#print axioms JsProof.Test262.FunctionEvalWithParam.Boundary.excluded_added
#print axioms JsProof.Test262.FunctionEvalWithParam.Boundary.excluded_comments
#print axioms JsProof.Test262.FunctionEvalWithParam.Boundary.excluded_capture

end JsProof.Test262.FunctionEvalWithParam.Boundary
