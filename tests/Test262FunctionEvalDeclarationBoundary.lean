import Test262FunctionEvalDeclaration
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.FunctionEvalDeclaration.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := FunctionEvalDeclaration.lexAll s | return false
  return (FunctionEvalDeclaration.parse ts).isSome

theorem excluded_indirect : admitted r#"assert.sameValue(new Function("(0,eval)('var foo = "+ "5;');" + "return foo;")(),5);"# = false := by kernel_rfl
theorem excluded_caller_scope : admitted r#"assert.sameValue(new Function("eval('var foo = "+ "5;');" + "return this.foo;")(),5);"# = false := by kernel_rfl
theorem excluded_eval_name : admitted r#"assert.sameValue(new Function("eval('var bar = "+ "5;');" + "return foo;")(),5);"# = false := by kernel_rfl
theorem excluded_altered : admitted r#"assert.sameValue(new Function("eval('let foo = "+ "5;');" + "return foo;")(),5);"# = false := by kernel_rfl
theorem excluded_uninvoked : admitted r#"assert.sameValue(new Function("eval('function foo(){return "+ "-0;}');" + "return foo;")(),-0);"# = false := by kernel_rfl
theorem excluded_excess : admitted r#"assert.sameValue(new Function("eval('var foo = "+ "5;');" + "return foo;")()(),5);"# = false := by kernel_rfl
theorem excluded_directive : admitted r#"assert.sameValue(new Function("'use strict';eval('var foo = "+ "5;');" + "return foo;")(),5);"# = false := by kernel_rfl
theorem excluded_escaped : admitted r#"assert.sameValue(new Function("eval('var foo = "+ "5;');" + "ret\u0075rn foo;")(),5);"# = false := by kernel_rfl
theorem excluded_suffix : admitted r#"assert.sameValue(new Function("eval('var foo = "+ "5;');" + "return foo;")(),5);0;"# = false := by kernel_rfl
theorem excluded_more : admitted r#"assert.sameValue(new Function("eval('var foo = "+ "5;');" + "return foo;")(),5);assert.sameValue(new Function("eval('var foo = "+ "5;');" + "return foo;")(),5);assert.sameValue(new Function("eval('var foo = "+ "5;');" + "return foo;")(),5);assert.sameValue(new Function("eval('var foo = "+ "5;');" + "return foo;")(),5);assert.sameValue(new Function("eval('var foo = "+ "5;');" + "return foo;")(),5);"# = false := by kernel_rfl
theorem excluded_unexpected : admitted r#"assert.sameValue(new Function("eval('var foo = "+ "5;boom();');" + "return foo;")(),5);"# = false := by kernel_rfl
theorem excluded_parameter : admitted r#"assert.sameValue(new Function('foo',"eval('var foo = "+ "5;');" + "return foo;")(),5);"# = false := by kernel_rfl
theorem excluded_partial : admitted r#"assert.sameValue(new Function("eval('var foo = "+ "');" + "return foo;")(),5);"# = false := by kernel_rfl
theorem excluded_extra : admitted r#"assert.sameValue(new Function("eval('var foo = "+ "5 trailing');" + "return foo;")(),5);"# = false := by kernel_rfl

#print axioms JsProof.Test262.FunctionEvalDeclaration.Boundary.excluded_indirect
#print axioms JsProof.Test262.FunctionEvalDeclaration.Boundary.excluded_caller_scope
#print axioms JsProof.Test262.FunctionEvalDeclaration.Boundary.excluded_eval_name
#print axioms JsProof.Test262.FunctionEvalDeclaration.Boundary.excluded_altered
#print axioms JsProof.Test262.FunctionEvalDeclaration.Boundary.excluded_uninvoked
#print axioms JsProof.Test262.FunctionEvalDeclaration.Boundary.excluded_excess
#print axioms JsProof.Test262.FunctionEvalDeclaration.Boundary.excluded_directive
#print axioms JsProof.Test262.FunctionEvalDeclaration.Boundary.excluded_escaped
#print axioms JsProof.Test262.FunctionEvalDeclaration.Boundary.excluded_suffix
#print axioms JsProof.Test262.FunctionEvalDeclaration.Boundary.excluded_more
#print axioms JsProof.Test262.FunctionEvalDeclaration.Boundary.excluded_unexpected
#print axioms JsProof.Test262.FunctionEvalDeclaration.Boundary.excluded_parameter
#print axioms JsProof.Test262.FunctionEvalDeclaration.Boundary.excluded_partial
#print axioms JsProof.Test262.FunctionEvalDeclaration.Boundary.excluded_extra

end JsProof.Test262.FunctionEvalDeclaration.Boundary
