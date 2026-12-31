import Test262FunctionFinallyReturn
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.FunctionFinallyReturn.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := FunctionFinallyReturn.lexAll s | return false
  return (FunctionFinallyReturn.parse ts).isSome

theorem excluded_bare : admitted r#"var f;f=function(){try{break;}finally{return 4;}};assert.sameValue(f(),4);"# = false := by kernel_rfl
theorem excluded_named : admitted r#"var f;f=function(){L:try{break;}finally{return 4;}};assert.sameValue(f(),4);"# = false := by kernel_rfl
theorem excluded_skip : admitted r#"var f;f=function(){L:try{continue;}finally{return 4;}};assert.sameValue(f(),4);"# = false := by kernel_rfl
theorem excluded_twice : admitted r#"var f;f=function(){L:L:return 3;};assert.sameValue(f(),3);"# = false := by kernel_rfl
theorem excluded_unknown : admitted r#"var f;f=function(){L:break X;};assert.sameValue(f(),2);"# = false := by kernel_rfl
theorem excluded_nl : admitted r#"var f;f=function(){return /*
*/2;};assert.sameValue(f(),2);"# = false := by kernel_rfl
theorem excluded_raise : admitted r#"var f;f=function(){throw
4;};var caught=false;try{f();}catch(e){assert.sameValue(e,4);caught=true;}assert.sameValue(caught,true);"# = false := by kernel_rfl
theorem excluded_label : admitted r#"var f;f=function(){L:break
L;};assert.sameValue(f(),2);"# = false := by kernel_rfl
theorem excluded_same : admitted r#"var f;f=function(){try{return 5;}finally{L:try{return 4;}finally{break L;}}} assert.sameValue(f(),5);"# = false := by kernel_rfl
theorem excluded_forever : admitted r#"var f;f=function(){do continue;while(true);};assert.sameValue(f(),1);"# = false := by kernel_rfl
theorem excluded_unreachable : admitted r#"var f;f=function(){try{return 4;}finally{continue;}};assert.sameValue(f(),4);"# = false := by kernel_rfl
theorem excluded_declaration : admitted r#"var f;f=function(){try{return 4;}finally{return 5;}};assert.sameValue(f(),5);f();"# = false := by kernel_rfl

#print axioms JsProof.Test262.FunctionFinallyReturn.Boundary.excluded_bare
#print axioms JsProof.Test262.FunctionFinallyReturn.Boundary.excluded_named
#print axioms JsProof.Test262.FunctionFinallyReturn.Boundary.excluded_skip
#print axioms JsProof.Test262.FunctionFinallyReturn.Boundary.excluded_twice
#print axioms JsProof.Test262.FunctionFinallyReturn.Boundary.excluded_unknown
#print axioms JsProof.Test262.FunctionFinallyReturn.Boundary.excluded_nl
#print axioms JsProof.Test262.FunctionFinallyReturn.Boundary.excluded_raise
#print axioms JsProof.Test262.FunctionFinallyReturn.Boundary.excluded_label
#print axioms JsProof.Test262.FunctionFinallyReturn.Boundary.excluded_same
#print axioms JsProof.Test262.FunctionFinallyReturn.Boundary.excluded_forever
#print axioms JsProof.Test262.FunctionFinallyReturn.Boundary.excluded_unreachable
#print axioms JsProof.Test262.FunctionFinallyReturn.Boundary.excluded_declaration

end JsProof.Test262.FunctionFinallyReturn.Boundary
