import Test262FunctionNameFor
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.FunctionNameFor.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := FunctionNameFor.lexAll s | none
  let c ← FunctionNameFor.parse ts
  return FunctionNameFor.check c

theorem wrong_context : checked r#"var exprs=[['function alias(){}',true],['async()=>{}',false],['class{}',false],];function testForInHead(expr,named){eval(`for(var forInHead=${expr} in {}){}`);assert.sameValue(forInHead.name,named?'alias':'misread');}for(var [expr,named] of exprs){testForInHead(expr,named);}"# = some false := by kernel_rfl
theorem misreported_class : checked r#"var exprs=[['class named{}',false],];function testForInHead(expr,named){eval(`for(var forInHead=${expr} in {}){}`);assert.sameValue(forInHead.name,named?'named':'forInHead');}for(var [expr,named] of exprs){testForInHead(expr,named);}"# = some false := by kernel_rfl
theorem missing_inference : checked r#"var exprs=[['()=>{}',false],];function testForInHead(expr,named){eval(`for(var forInHead=${expr} in {}){}`);assert.sameValue(forInHead.name,named?'named':'');}for(var [expr,named] of exprs){testForInHead(expr,named);}"# = some false := by kernel_rfl

#print axioms JsProof.Test262.FunctionNameFor.Wrong.wrong_context
#print axioms JsProof.Test262.FunctionNameFor.Wrong.misreported_class
#print axioms JsProof.Test262.FunctionNameFor.Wrong.missing_inference

end JsProof.Test262.FunctionNameFor.Wrong
