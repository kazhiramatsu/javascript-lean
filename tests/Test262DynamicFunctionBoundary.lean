import Test262DynamicFunction
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DynamicFunction.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := DynamicFunction.lexAll s | return false
  return (DynamicFunction.parse ts).isSome

theorem excluded_collision : admitted r#"var Function=Function("return 1;");assert.sameValue(Function(),1);"# = false := by kernel_rfl
theorem excluded_repeated_name : admitted r#"var src="return 0;";var src="return 1;";var get=Function(src);assert.sameValue(get(),1);"# = false := by kernel_rfl
theorem excluded_unsupported_expression : admitted r#"var get=Function(build());assert.sameValue(get(),1);"# = false := by kernel_rfl
theorem excluded_return_gap : admitted r#"var spec={toString:function(){return
"return 1;";}};try{var get = new Function(spec);}catch(problem){throw new Test262Error("compile "+problem);} assert.sameValue(get(),1);"# = false := by kernel_rfl
theorem excluded_throw_gap : admitted r#"var spec={toString:function(){throw
"gone";}}; try{var get=Function(spec);throw new Test262Error("no error");}catch(problem){assert.sameValue(problem,"gone");} "# = false := by kernel_rfl
theorem excluded_missing_asi : admitted r#"var spec={toString:function(){return "return 7";}}try{var get = new Function(spec);}catch(problem){throw new Test262Error("compile "+problem);} assert.sameValue(get(),7);"# = false := by kernel_rfl
theorem excluded_omitted_check : admitted r#"var get=Function("return 7;");"# = false := by kernel_rfl
theorem excluded_wrong_catch : admitted r#"try{var get=Function(9,"");throw new Test262Error("miss");}catch(SyntaxError){assert(SyntaxError instanceof SyntaxError);}"# = false := by kernel_rfl
theorem excluded_mismatched_name : admitted r#"var get=Function("return 9;");assert.sameValue(other(),9);"# = false := by kernel_rfl
theorem excluded_trailing_statement : admitted r#"var get=Function("return true;");assert(get());observe();"# = false := by kernel_rfl

#print axioms JsProof.Test262.DynamicFunction.Boundary.excluded_collision
#print axioms JsProof.Test262.DynamicFunction.Boundary.excluded_repeated_name
#print axioms JsProof.Test262.DynamicFunction.Boundary.excluded_unsupported_expression
#print axioms JsProof.Test262.DynamicFunction.Boundary.excluded_return_gap
#print axioms JsProof.Test262.DynamicFunction.Boundary.excluded_throw_gap
#print axioms JsProof.Test262.DynamicFunction.Boundary.excluded_missing_asi
#print axioms JsProof.Test262.DynamicFunction.Boundary.excluded_omitted_check
#print axioms JsProof.Test262.DynamicFunction.Boundary.excluded_wrong_catch
#print axioms JsProof.Test262.DynamicFunction.Boundary.excluded_mismatched_name
#print axioms JsProof.Test262.DynamicFunction.Boundary.excluded_trailing_statement

end JsProof.Test262.DynamicFunction.Boundary
