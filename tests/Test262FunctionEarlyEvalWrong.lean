import Test262FunctionEarlyEval
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.FunctionEarlyEval.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := FunctionEarlyEval.lex s | none
  let c ← FunctionEarlyEval.parse ts
  return FunctionEarlyEval.check false c

theorem simple : checked r#"assert.throws(SyntaxError,()=>eval(`
function f2(n,n){}
`));"# = some false := by kernel_rfl
theorem same_var : checked r#"assert.throws(SyntaxError,()=>eval(`
function a2(z=1){var z;}
`));"# = some false := by kernel_rfl
theorem arrow_no_line : checked r#"assert.throws(SyntaxError,()=>eval(`
(q,b = 3, ...r) =>{}
`));"# = some false := by kernel_rfl
theorem method_ok : checked r#"assert.throws(SyntaxError,()=>eval(`
({a3(z, ...r){}})
`));"# = some false := by kernel_rfl
theorem last_ok : checked r#"assert.throws(SyntaxError,()=>eval(`
({a3(a,a){}})
`));assert.throws(SyntaxError,()=>eval(`
({a3(y){}})
`));"# = some false := by kernel_rfl

#print axioms JsProof.Test262.FunctionEarlyEval.Wrong.simple
#print axioms JsProof.Test262.FunctionEarlyEval.Wrong.same_var
#print axioms JsProof.Test262.FunctionEarlyEval.Wrong.arrow_no_line
#print axioms JsProof.Test262.FunctionEarlyEval.Wrong.method_ok
#print axioms JsProof.Test262.FunctionEarlyEval.Wrong.last_ok

end JsProof.Test262.FunctionEarlyEval.Wrong
