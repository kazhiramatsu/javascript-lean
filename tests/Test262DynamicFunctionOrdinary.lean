import Test262DynamicFunction
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DynamicFunction.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := DynamicFunction.lexAll s | none
  let c ← DynamicFunction.parse ts
  return DynamicFunction.check c

theorem staged_arguments : checked r#"var k=0;var arg={toString:function(){return "v"+(++k)}}; var get=Function(arg,arg+","+arg,"return v1+v2+v3;");assert.sameValue(get("A","B","C"),"BCA");assert.sameValue(k,3);"# = some true := by kernel_rfl
theorem partial_assignment : checked r#"var key={toString:function(){key=8;return "amount";}}; var src={toString:function(){throw "gone";}}; try{var get=new Function(key,src);throw new Test262Error("no error");}catch(problem){assert.sameValue(problem,"gone");} assert.sameValue(key,8);"# = some true := by kernel_rfl
theorem escaped_literal : checked r#"var spec=Object('return \'R\''); try{var get = new Function(spec);}catch(problem){throw new Test262Error("compile "+problem);} assert.sameValue(get(),'\u0052');"# = some true := by kernel_rfl
theorem dynamic_decimal : checked r#"var spec="return 3.5;"; try{var get = new Function(spec);}catch(problem){throw new Test262Error("compile "+problem);} assert.sameValue(get.constructor,Function);assert.sameValue(get(),3.5);"# = some true := by kernel_rfl
theorem arithmetic_then_text : checked r#"var get=Function("left,right","unit","return left+right+unit;"); assert(get instanceof Function);assert.sameValue(get(8,2,"kg"),"10kg");"# = some true := by kernel_rfl
theorem body_grammar : checked r#"try{var get=new Function("var 9=0;");throw new Test262Error("no error");}catch(problem){assert(problem instanceof SyntaxError);} "# = some true := by kernel_rfl
theorem invalid_parameter : checked r#"try{var get=Function(null,"return this;");throw new Test262Error("no error");}catch(problem){assert(problem instanceof SyntaxError);} "# = some true := by kernel_rfl
theorem parameter_throws : checked r#"var key={toString:function(){throw 15;}}
try{var get=Function(key,"return this;"); throw new Test262Error("did not throw");}catch(problem){assert.sameValue(problem,15);}"# = some true := by kernel_rfl
theorem hoisted_this : checked r#"var get=new Function(later,"return this;"); assert.sameValue(get(),this); var later;"# = some true := by kernel_rfl
theorem duplicate_parameters : checked r#"var get=Function("spot,spot","return spot;"); assert.sameValue(get(5,8),8);"# = some true := by kernel_rfl
theorem boxed_fallthrough : checked r#"var spec=new Object(7); try{var get = new Function(spec);}catch(problem){throw new Test262Error("compile "+problem);} assert.sameValue(get(),undefined);"# = some true := by kernel_rfl
theorem argument_read : checked r#"var get=Function("return arguments[1]");assert.sameValue(get("A","B"),"B");"# = some true := by kernel_rfl

#print axioms JsProof.Test262.DynamicFunction.Ordinary.staged_arguments
#print axioms JsProof.Test262.DynamicFunction.Ordinary.partial_assignment
#print axioms JsProof.Test262.DynamicFunction.Ordinary.escaped_literal
#print axioms JsProof.Test262.DynamicFunction.Ordinary.dynamic_decimal
#print axioms JsProof.Test262.DynamicFunction.Ordinary.arithmetic_then_text
#print axioms JsProof.Test262.DynamicFunction.Ordinary.body_grammar
#print axioms JsProof.Test262.DynamicFunction.Ordinary.invalid_parameter
#print axioms JsProof.Test262.DynamicFunction.Ordinary.parameter_throws
#print axioms JsProof.Test262.DynamicFunction.Ordinary.hoisted_this
#print axioms JsProof.Test262.DynamicFunction.Ordinary.duplicate_parameters
#print axioms JsProof.Test262.DynamicFunction.Ordinary.boxed_fallthrough
#print axioms JsProof.Test262.DynamicFunction.Ordinary.argument_read

end JsProof.Test262.DynamicFunction.Ordinary
