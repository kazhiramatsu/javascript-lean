import Test262FunctionEvalDeclaration
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.FunctionEvalDeclaration.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := FunctionEvalDeclaration.lexAll s | none
  let c ← FunctionEvalDeclaration.parse ts
  return FunctionEvalDeclaration.check c

theorem bad_zero : checked r#"assert.sameValue(new Function("eval('var foo = "+ "-0;');" + "return foo;")(),0);"# = some false := by kernel_rfl
theorem bad_numeric : checked r#"assert.sameValue(new Function("eval('function foo(){return "+ "200;}');" + "return foo;")()(),201);"# = some false := by kernel_rfl
theorem bad_truth : checked r#"assert.sameValue(new Function("eval('var foo = "+ "false;');" + "return foo;")(),true);"# = some false := by kernel_rfl
theorem bad_repeat : checked r#"assert.sameValue(new Function("eval('var foo = "+ "5;');" + "return foo;")(),5);assert.sameValue(new Function("eval('function foo(){return "+ "NaN;}');" + "return foo;")()(),5);"# = some false := by kernel_rfl
theorem bad_eof : checked r#"assert.sameValue(new Function("eval('var foo = "+ "5');" + "return foo;")(),6);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.FunctionEvalDeclaration.Wrong.bad_zero
#print axioms JsProof.Test262.FunctionEvalDeclaration.Wrong.bad_numeric
#print axioms JsProof.Test262.FunctionEvalDeclaration.Wrong.bad_truth
#print axioms JsProof.Test262.FunctionEvalDeclaration.Wrong.bad_repeat
#print axioms JsProof.Test262.FunctionEvalDeclaration.Wrong.bad_eof

end JsProof.Test262.FunctionEvalDeclaration.Wrong
