import Test262FunctionNameFor
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.FunctionNameFor.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := FunctionNameFor.lexAll s | return false
  return (FunctionNameFor.parse ts).isSome

theorem excluded_bad_hole : admitted r#"var exprs=[['function alias(){}',true],['async()=>{}',false],['class{}',false],];function testForInHead(expr,named){eval(`for(var forInHead=${named} in {}){}`);assert.sameValue(forInHead.name,named?'alias':'forInHead');}for(var [expr,named] of exprs){testForInHead(expr,named);}"# = false := by kernel_rfl
theorem excluded_repeat_hole : admitted r#"var exprs=[['function alias(){}',true],['async()=>{}',false],['class{}',false],];function testForInHead(expr,named){eval(`for(var forInHead=${expr}${expr} in {}){}`);assert.sameValue(forInHead.name,named?'alias':'forInHead');}for(var [expr,named] of exprs){testForInHead(expr,named);}"# = false := by kernel_rfl
theorem excluded_quoted : admitted r#"var exprs=[['function alias(){}',true],['async()=>{}',false],['class{}',false],];function testForInHead(expr,named){eval("for(var forInHead=${expr} in {}){}");assert.sameValue(forInHead.name,named?'alias':'forInHead');}for(var [expr,named] of exprs){testForInHead(expr,named);}"# = false := by kernel_rfl
theorem excluded_rhs : admitted r#"var exprs=[['function alias(){}',true],['async()=>{}',false],['class{get name(){}}',false],];function testForInHead(expr,named){eval(`for(var forInHead=${expr} in {}){}`);assert.sameValue(forInHead.name,named?'alias':'forInHead');}for(var [expr,named] of exprs){testForInHead(expr,named);}"# = false := by kernel_rfl
theorem excluded_backslash : admitted r#"var exprs=[['function \x41(){}',true],['async()=>{}',false],['class{}',false],];function testForInHead(expr,named){eval(`for(var forInHead=${expr} in {}){}`);assert.sameValue(forInHead.name,named?'alias':'forInHead');}for(var [expr,named] of exprs){testForInHead(expr,named);}"# = false := by kernel_rfl
theorem excluded_body : admitted r#"var exprs=[['function *() {}',false],['async function named(){}',true],['()=>{}',false],];function testForInHead(expr,named){eval(`for(var forInHead=${expr} in {}){}`);return;assert.sameValue(forInHead.name,named?'named':'forInHead');}for(var [expr,named] of exprs){testForInHead(expr,named);}"# = false := by kernel_rfl
theorem excluded_tail : admitted r#"var exprs=[['function(){}',false],['function*named(){}',true],['class named{}',true],];function testForInHead(expr,named){eval(`for(var forInHead=${expr} in {}){}`);assert.sameValue(forInHead.name,named?'named':'forInHead');}for(var [expr,named] of exprs){testForInHead(expr,named);}{}"# = false := by kernel_rfl
theorem excluded_empty : admitted r#"var exprs=[];function testForInHead(expr,named){eval(`for(var forInHead=${expr} in {}){}`);assert.sameValue(forInHead.name,named?'named':'forInHead');}for(var [expr,named] of exprs){testForInHead(expr,named);}"# = false := by kernel_rfl
theorem excluded_async_gen : admitted r#"var exprs=[['async function*(){}',false],];function testForInHead(expr,named){eval(`for(var forInHead=${expr} in {}){}`);assert.sameValue(forInHead.name,named?'named':'forInHead');}for(var [expr,named] of exprs){testForInHead(expr,named);}"# = false := by kernel_rfl

#print axioms JsProof.Test262.FunctionNameFor.Boundary.excluded_bad_hole
#print axioms JsProof.Test262.FunctionNameFor.Boundary.excluded_repeat_hole
#print axioms JsProof.Test262.FunctionNameFor.Boundary.excluded_quoted
#print axioms JsProof.Test262.FunctionNameFor.Boundary.excluded_rhs
#print axioms JsProof.Test262.FunctionNameFor.Boundary.excluded_backslash
#print axioms JsProof.Test262.FunctionNameFor.Boundary.excluded_body
#print axioms JsProof.Test262.FunctionNameFor.Boundary.excluded_tail
#print axioms JsProof.Test262.FunctionNameFor.Boundary.excluded_empty
#print axioms JsProof.Test262.FunctionNameFor.Boundary.excluded_async_gen

end JsProof.Test262.FunctionNameFor.Boundary
