import Test262FunctionEarlyEval
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.FunctionEarlyEval.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := FunctionEarlyEval.lex s | none
  let c ← FunctionEarlyEval.parse ts
  return FunctionEarlyEval.check false c

theorem arrow : checked r#"assert.throws(SyntaxError,()=>eval(`
(c, ...c)=>{};
`));"# = some true := by kernel_rfl
theorem ordinary_rest : checked r#"function a0(x,x){} assert.throws(SyntaxError,()=>eval(`
function a1(b,b, ...d){}
`));"# = some true := by kernel_rfl
theorem duplicated : checked r#"assert.throws(SyntaxError,()=>eval(`
({q0(z,z){}});
`));"# = some true := by kernel_rfl
theorem newline : checked r#"assert.throws(SyntaxError,()=>eval("(q/*ok*/, ...b)/*\n*/=>{}"));"# = some true := by kernel_rfl
theorem lexical : checked r#"function b2(x=3){var x;} assert.throws(SyntaxError,()=>{eval(`
function g1(n=0){let n;}
`);});"# = some true := by kernel_rfl
theorem constant : checked r#"assert.throws(SyntaxError,()=>eval(`
function g1(n=1){const k;}
`));"# = some true := by kernel_rfl

#print axioms JsProof.Test262.FunctionEarlyEval.Ordinary.arrow
#print axioms JsProof.Test262.FunctionEarlyEval.Ordinary.ordinary_rest
#print axioms JsProof.Test262.FunctionEarlyEval.Ordinary.duplicated
#print axioms JsProof.Test262.FunctionEarlyEval.Ordinary.newline
#print axioms JsProof.Test262.FunctionEarlyEval.Ordinary.lexical
#print axioms JsProof.Test262.FunctionEarlyEval.Ordinary.constant

end JsProof.Test262.FunctionEarlyEval.Ordinary
