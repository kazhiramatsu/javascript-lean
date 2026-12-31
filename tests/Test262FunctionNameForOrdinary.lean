import Test262FunctionNameFor
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.FunctionNameFor.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := FunctionNameFor.lexAll s | none
  let c ← FunctionNameFor.parse ts
  return FunctionNameFor.check c

theorem different_binding : checked r#"var exprs=[['function alias(){}',true],['async()=>{}',false],['class{}',false],];function testForInHead(expr,named){eval(`for(var forInHead=${expr} in {}){}`);assert.sameValue(forInHead.name,named?'alias':'forInHead');}for(var [expr,named] of exprs){testForInHead(expr,named);}"# = some true := by kernel_rfl
theorem async_explicit : checked r#"var exprs=[['function *() {}',false],['async function named(){}',true],['()=>{}',false],];function testForInHead(expr,named){eval(`for(var forInHead=${expr} in {}){}`);assert.sameValue(forInHead.name,named?'named':'forInHead');}for(var [expr,named] of exprs){testForInHead(expr,named);}"# = some true := by kernel_rfl
theorem generator_local : checked r#"var exprs=[['function(){}',false],['function*named(){}',true],['class named{}',true],];function testForInHead(expr,named){eval(`for(var forInHead=${expr} in {}){}`);assert.sameValue(forInHead.name,named?'named':'forInHead');}for(var [expr,named] of exprs){testForInHead(expr,named);}"# = some true := by kernel_rfl

#print axioms JsProof.Test262.FunctionNameFor.Ordinary.different_binding
#print axioms JsProof.Test262.FunctionNameFor.Ordinary.async_explicit
#print axioms JsProof.Test262.FunctionNameFor.Ordinary.generator_local

end JsProof.Test262.FunctionNameFor.Ordinary
