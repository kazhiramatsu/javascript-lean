import Test262FunctionFinallyReturn
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.FunctionFinallyReturn.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := FunctionFinallyReturn.lexAll s | none
  let c ← FunctionFinallyReturn.parse ts
  return FunctionFinallyReturn.check c

theorem keep_wrong : checked r#"var f;f=function(){try{return 8;}finally{return 5;}};assert.sameValue(f(),8);"# = some false := by kernel_rfl
theorem catch_wrong : checked r#"var f;f=function(){try{return 8;}finally{throw 2;}};var caught=false;try{f();}catch(e){assert.sameValue(e,8);caught=true;}assert.sameValue(caught,true);"# = some false := by kernel_rfl
theorem crossed : checked r#"var f;f=function(){try{return 7;}finally{do try{return 3;}finally{break;}while(0);}};assert.sameValue(f(),3);"# = some false := by kernel_rfl
theorem return_wrong : checked r#"var f;f=function(){do try{return 3;}finally{continue;}while(0);return 6;};assert.sameValue(f(),3);"# = some false := by kernel_rfl
theorem not_thrown : checked r#"var f;f=function(){try{return 8;}finally{return 9;}};var caught=false;try{f();}catch(e){assert.sameValue(e,8);caught=true;}assert.sameValue(caught,true);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.FunctionFinallyReturn.Wrong.keep_wrong
#print axioms JsProof.Test262.FunctionFinallyReturn.Wrong.catch_wrong
#print axioms JsProof.Test262.FunctionFinallyReturn.Wrong.crossed
#print axioms JsProof.Test262.FunctionFinallyReturn.Wrong.return_wrong
#print axioms JsProof.Test262.FunctionFinallyReturn.Wrong.not_thrown

end JsProof.Test262.FunctionFinallyReturn.Wrong
