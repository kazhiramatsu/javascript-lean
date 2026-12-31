import Test262FunctionEvalDeclaration
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.FunctionEvalDeclaration.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := FunctionEvalDeclaration.lexAll s | none
  let c ← FunctionEvalDeclaration.parse ts
  return FunctionEvalDeclaration.check c

theorem plain_value : checked r#"assert.sameValue(new Function("eval('var foo = "+ "5;');" + "return foo;")(),5);"# = some true := by kernel_rfl
theorem negative_zero : checked r#"assert.sameValue(new Function("eval('function foo(){return "+ "-0;}');" + "return foo;")()(),-0);"# = some true := by kernel_rfl
theorem flag_variable : checked r#"assert.sameValue(new Function("eval('var foo = "+ "true;');" + "return foo;")(),true);"# = some true := by kernel_rfl
theorem nan_closure : checked r#"assert.sameValue(new Function("eval('function foo(){return "+ "NaN;}');" + "return foo;")()(),NaN);"# = some true := by kernel_rfl
theorem fresh_bindings : checked r#"assert.sameValue(new Function("eval('var foo = "+ "5;');" + "return foo;")(),5);assert.sameValue(new Function("eval('function foo(){return "+ "-0;}');" + "return foo;")()(),-0);assert.sameValue(new Function("eval('var foo = "+ "true;');" + "return foo;")(),true);"# = some true := by kernel_rfl
theorem callable_variable : checked r#"assert.sameValue(new Function("eval('function foo(){return "+ "null;}');" + "return foo;")()(),null);"# = some true := by kernel_rfl
theorem at_end : checked r#"assert.sameValue(new Function("eval('var foo = "+ "5');" + "return foo;")(),5);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.FunctionEvalDeclaration.Ordinary.plain_value
#print axioms JsProof.Test262.FunctionEvalDeclaration.Ordinary.negative_zero
#print axioms JsProof.Test262.FunctionEvalDeclaration.Ordinary.flag_variable
#print axioms JsProof.Test262.FunctionEvalDeclaration.Ordinary.nan_closure
#print axioms JsProof.Test262.FunctionEvalDeclaration.Ordinary.fresh_bindings
#print axioms JsProof.Test262.FunctionEvalDeclaration.Ordinary.callable_variable
#print axioms JsProof.Test262.FunctionEvalDeclaration.Ordinary.at_end

end JsProof.Test262.FunctionEvalDeclaration.Ordinary
