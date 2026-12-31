import Test262FunctionFinallyReturn
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.FunctionFinallyReturn.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := FunctionFinallyReturn.lexAll s | none
  let c ← FunctionFinallyReturn.parse ts
  return FunctionFinallyReturn.check c

theorem unchanged : checked r#"var f;f=function(){try{return 8;}finally{}};assert.sameValue(f(),8);"# = some true := by kernel_rfl
theorem newer : checked r#"var f;f=function(){try{return 8;}finally{return 3;}};assert.sameValue(f(),3);"# = some true := by kernel_rfl
theorem caught_exception : checked r#"var f;f=function(){try{return 7;}finally{throw 6;}};var caught=false;try{f();}catch(e){assert.sameValue(e,6);caught=true;}assert.sameValue(caught,true);"# = some true := by kernel_rfl
theorem exited : checked r#"var f;f=function(){do try{return 3;}finally{break;}while(0);return 9;};assert.sameValue(f(),9);"# = some true := by kernel_rfl
theorem skipped : checked r#"var f;f=function(){do try{return 3;}finally{continue;}while(0);return 2;};assert.sameValue(f(),2);"# = some true := by kernel_rfl
theorem handle_label : checked r#"var f;f=function(){L:try{return 1;}finally{break L;}return 5;};assert.sameValue(f(),5);"# = some true := by kernel_rfl
theorem nested_stop : checked r#"var f;f=function(){try{return 8;}finally{do try{return 3;}finally{break;}while(0);}};assert.sameValue(f(),8);"# = some true := by kernel_rfl
theorem inner_continue : checked r#"var f;f=function(){try{return 8;}finally{do try{return 3;}finally{continue;}while(0);}};assert.sameValue(f(),8);"# = some true := by kernel_rfl
theorem automatic : checked r#"var f;f=function(){try{return 5;}finally{L:try{return 4;}finally{break L;}}}
assert.sameValue(f(),5);"# = some true := by kernel_rfl
theorem handle_inner : checked r#"var f;f=function(){try{return 8;}finally{try{try{return 9;}finally{throw 3;}}catch(e){}}};assert.sameValue(f(),8);"# = some true := by kernel_rfl
theorem overwrite_twice : checked r#"var f;f=function(){try{return 3;}finally{try{return 1;}finally{do try{return 3;}finally{break;}while(0);}}};assert.sameValue(f(),1);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.FunctionFinallyReturn.Ordinary.unchanged
#print axioms JsProof.Test262.FunctionFinallyReturn.Ordinary.newer
#print axioms JsProof.Test262.FunctionFinallyReturn.Ordinary.caught_exception
#print axioms JsProof.Test262.FunctionFinallyReturn.Ordinary.exited
#print axioms JsProof.Test262.FunctionFinallyReturn.Ordinary.skipped
#print axioms JsProof.Test262.FunctionFinallyReturn.Ordinary.handle_label
#print axioms JsProof.Test262.FunctionFinallyReturn.Ordinary.nested_stop
#print axioms JsProof.Test262.FunctionFinallyReturn.Ordinary.inner_continue
#print axioms JsProof.Test262.FunctionFinallyReturn.Ordinary.automatic
#print axioms JsProof.Test262.FunctionFinallyReturn.Ordinary.handle_inner
#print axioms JsProof.Test262.FunctionFinallyReturn.Ordinary.overwrite_twice

end JsProof.Test262.FunctionFinallyReturn.Ordinary
