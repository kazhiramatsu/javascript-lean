import Test262FunctionEvalWithParam
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.FunctionEvalWithParam.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := FunctionEvalWithParam.lexAll s | none
  let c ← FunctionEvalWithParam.parse ts
  return FunctionEvalWithParam.check c

theorem strict_empty : checked r#"function f(a=eval(`function g(){'use strict';return this;}with({}){g()}`)){return a;}assert.sameValue(f(),undefined);"# = some true := by kernel_rfl
theorem sloppy_outer : checked r#"function f(a=eval(`function g(){return this;}with({}){g()}`)){return a;}assert.sameValue(f(),globalThis);"# = some true := by kernel_rfl
theorem shadows : checked r#"function f(a=eval(`function g(){'use strict';return this===undefined;}with({g}){g()}`)){return a;}assert.sameValue(f(),false);"# = some true := by kernel_rfl
theorem masked_out : checked r#"function f(a=eval(`function g(){'use strict';return this===undefined;}with({g,[Symbol.unscopables]:{g:true}}){g()}`)){return a;}assert.sameValue(f(),true);"# = some true := by kernel_rfl
theorem visible_item : checked r#"function f(a=eval(`function g(){'use strict';return this===undefined;}with({g,[Symbol.unscopables]:{g:false}}){g()}`)){return a;}assert.sameValue(f(),false);"# = some true := by kernel_rfl
theorem line_breaks : checked r#"function f(a=eval(`function g(){'use strict';return this;}

with({}){g() /* body */
}`)){return a;}assert.sameValue(f(),undefined);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.FunctionEvalWithParam.Ordinary.strict_empty
#print axioms JsProof.Test262.FunctionEvalWithParam.Ordinary.sloppy_outer
#print axioms JsProof.Test262.FunctionEvalWithParam.Ordinary.shadows
#print axioms JsProof.Test262.FunctionEvalWithParam.Ordinary.masked_out
#print axioms JsProof.Test262.FunctionEvalWithParam.Ordinary.visible_item
#print axioms JsProof.Test262.FunctionEvalWithParam.Ordinary.line_breaks

end JsProof.Test262.FunctionEvalWithParam.Ordinary
