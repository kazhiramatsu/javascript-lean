import Test262FunctionEvalWithParam
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.FunctionEvalWithParam.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := FunctionEvalWithParam.lexAll s | none
  let c ← FunctionEvalWithParam.parse ts
  return FunctionEvalWithParam.check c

theorem wrong_global : checked r#"function f(a=eval(`function g(){'use strict';return this;}with({}){g()}`)){return a;}assert.sameValue(f(),globalThis);"# = some false := by kernel_rfl
theorem wrong_binding : checked r#"function f(a=eval(`function g(){return this;}with({}){g()}`)){return a;}assert.sameValue(f(),undefined);"# = some false := by kernel_rfl
theorem wrong_mask : checked r#"function f(a=eval(`function g(){'use strict';return this===undefined;}with({g,[Symbol.unscopables]:{g:true}}){g()}`)){return a;}assert.sameValue(f(),false);"# = some false := by kernel_rfl
theorem wrong_owner : checked r#"function f(a=eval(`function g(){'use strict';return this===undefined;}with({g}){g()}`)){return a;}assert.sameValue(f(),true);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.FunctionEvalWithParam.Wrong.wrong_global
#print axioms JsProof.Test262.FunctionEvalWithParam.Wrong.wrong_binding
#print axioms JsProof.Test262.FunctionEvalWithParam.Wrong.wrong_mask
#print axioms JsProof.Test262.FunctionEvalWithParam.Wrong.wrong_owner

end JsProof.Test262.FunctionEvalWithParam.Wrong
