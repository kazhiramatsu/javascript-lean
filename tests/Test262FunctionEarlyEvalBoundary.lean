import Test262FunctionEarlyEval
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.FunctionEarlyEval.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := FunctionEarlyEval.lex s | return false
  return (FunctionEarlyEval.parse ts).isSome

theorem excluded_method_expression : admitted r#"assert.throws(SyntaxError,()=>eval(`
function(){}
`));"# = false := by kernel_rfl
theorem excluded_unknown : admitted r#"assert.throws(SyntaxError,()=>eval(`
return;
`));"# = false := by kernel_rfl
theorem excluded_trailing : admitted r#"assert.throws(SyntaxError,()=>eval(`
(a,a)=>{}; alert();
`));"# = false := by kernel_rfl
theorem excluded_outer_gap : admitted r#"assert.throws(SyntaxError,()
=>eval(`
(a,a)=>{};
`));"# = false := by kernel_rfl
theorem excluded_dynamic : admitted r#"assert.throws(SyntaxError,()=>eval(text+`
(a,a)=>{};
`));"# = false := by kernel_rfl
theorem excluded_rest_tail : admitted r#"assert.throws(SyntaxError,()=>eval(`
(a,...a,b)=>{}
`));"# = false := by kernel_rfl
theorem excluded_broken_quote : admitted r#"assert.throws(SyntaxError,()=>eval(`
(a,a)=>{
`));"# = false := by kernel_rfl
theorem excluded_injection : admitted r#"assert.throws(SyntaxError,()=>eval(`
(a,a)=>{ ${x} }
`));"# = false := by kernel_rfl
theorem excluded_local_eval : admitted r#"function eval(){}assert.throws(SyntaxError,()=>eval(`
(a,a)=>{}
`));"# = false := by kernel_rfl
theorem excluded_empty : admitted r#"function a0(x,x){} "# = false := by kernel_rfl
theorem excluded_wrong_error : admitted r#"assert.throws(TypeError,()=>eval(`
(a,a)=>{}
`));"# = false := by kernel_rfl

#print axioms JsProof.Test262.FunctionEarlyEval.Boundary.excluded_method_expression
#print axioms JsProof.Test262.FunctionEarlyEval.Boundary.excluded_unknown
#print axioms JsProof.Test262.FunctionEarlyEval.Boundary.excluded_trailing
#print axioms JsProof.Test262.FunctionEarlyEval.Boundary.excluded_outer_gap
#print axioms JsProof.Test262.FunctionEarlyEval.Boundary.excluded_dynamic
#print axioms JsProof.Test262.FunctionEarlyEval.Boundary.excluded_rest_tail
#print axioms JsProof.Test262.FunctionEarlyEval.Boundary.excluded_broken_quote
#print axioms JsProof.Test262.FunctionEarlyEval.Boundary.excluded_injection
#print axioms JsProof.Test262.FunctionEarlyEval.Boundary.excluded_local_eval
#print axioms JsProof.Test262.FunctionEarlyEval.Boundary.excluded_empty
#print axioms JsProof.Test262.FunctionEarlyEval.Boundary.excluded_wrong_error

end JsProof.Test262.FunctionEarlyEval.Boundary
