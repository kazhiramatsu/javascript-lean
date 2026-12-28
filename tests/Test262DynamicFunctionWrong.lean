import Test262DynamicFunction
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DynamicFunction.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := DynamicFunction.lexAll s | none
  let c ← DynamicFunction.parse ts
  return DynamicFunction.check c

theorem late_conversion : checked r#"var k=0;var arg={toString:function(){return "v"+(++k)}}; var get=Function(arg,arg+","+arg,"return v1+v2+v3;");assert.sameValue(get("A","B","C"),"ABC");"# = some false := by kernel_rfl
theorem rolled_back : checked r#"var key={toString:function(){key=8;return "amount";}}; var src={toString:function(){throw "gone";}}; try{var get=new Function(key,src);throw new Test262Error("no error");}catch(problem){assert.sameValue(problem,"gone");} assert.sameValue(key,3);"# = some false := by kernel_rfl
theorem incorrect_kind : checked r#"var spec={toString:function(){throw 4;}};try{var get=new Function(spec);throw new Test262Error("no error");}catch(problem){assert(problem instanceof SyntaxError);} "# = some false := by kernel_rfl
theorem left_association : checked r#"var get=Function("a,b,c","return a+b+c;");assert.sameValue(get(8,2,"kg"),"82kg");"# = some false := by kernel_rfl
theorem first_duplicate : checked r#"var get=new Function("v,v","return v;");assert.sameValue(get(3,4),3);"# = some false := by kernel_rfl
theorem out_of_range : checked r#"var get=Function("return arguments[2]");assert.sameValue(get(1,2),2);"# = some false := by kernel_rfl
theorem first_callback : checked r#"var key={toString:function(){throw "first";}};var src={toString:function(){throw "gone";}};try{var get=Function(key,src);throw new Test262Error("no error");}catch(problem){assert.sameValue(problem,"gone");} "# = some false := by kernel_rfl

#print axioms JsProof.Test262.DynamicFunction.Wrong.late_conversion
#print axioms JsProof.Test262.DynamicFunction.Wrong.rolled_back
#print axioms JsProof.Test262.DynamicFunction.Wrong.incorrect_kind
#print axioms JsProof.Test262.DynamicFunction.Wrong.left_association
#print axioms JsProof.Test262.DynamicFunction.Wrong.first_duplicate
#print axioms JsProof.Test262.DynamicFunction.Wrong.out_of_range
#print axioms JsProof.Test262.DynamicFunction.Wrong.first_callback

end JsProof.Test262.DynamicFunction.Wrong
