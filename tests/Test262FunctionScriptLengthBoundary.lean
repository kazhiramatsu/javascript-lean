import Test262FunctionScriptLength
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.FunctionScriptLength.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := FunctionScriptLength.lexAll s | return false
  return (FunctionScriptLength.parse ts).isSome

theorem excluded_strict : admitted r#"'use strict';var f=function(a1,a2){};var desc=Object.getOwnPropertyDescriptor(f,'length');Object.defineProperty(f,'length',{value:11});assert.sameValue(desc.value,2);assert.sameValue(f.length,11);"# = false := by kernel_rfl
theorem excluded_newline : admitted r#"function mkfun(){function fun(a1,a2,a3){}return
fun;}var h=mkfun();var g=mkfun();delete g.length;assert.sameValue(h.length,3);assert.sameValue(g.length,0);assert.sameValue(mkfun().length,3);"# = false := by kernel_rfl
theorem excluded_duplicate : admitted r#"var f=function(a1,a1){};var desc=Object.getOwnPropertyDescriptor(f,'length');Object.defineProperty(f,'length',{value:11});assert.sameValue(desc.value,2);assert.sameValue(f.length,11);"# = false := by kernel_rfl
theorem excluded_defaults : admitted r#"var f=function(a1,a2=1){};var desc=Object.getOwnPropertyDescriptor(f,'length');Object.defineProperty(f,'length',{value:11});assert.sameValue(desc.value,2);assert.sameValue(f.length,11);"# = false := by kernel_rfl
theorem excluded_exec : admitted r#"var f=function(a1,a2){return 2;};var desc=Object.getOwnPropertyDescriptor(f,'length');Object.defineProperty(f,'length',{value:11});assert.sameValue(desc.value,2);assert.sameValue(f.length,11);"# = false := by kernel_rfl
theorem excluded_local : admitted r#"var f=function(a1,a2){};var Object=Object.getOwnPropertyDescriptor(f,'length');Object.defineProperty(f,'length',{value:11});assert.sameValue(desc.value,2);assert.sameValue(f.length,11);"# = false := by kernel_rfl
theorem excluded_getter : admitted r#"var f=function(a1,a2){};var desc=Object.getOwnPropertyDescriptor(f,'length');Object.defineProperty(f,'length',{get:11});assert.sameValue(desc.value,2);assert.sameValue(f.length,11);"# = false := by kernel_rfl
theorem excluded_no_assert : admitted r#"var f=function(a1,a2){};var desc=Object.getOwnPropertyDescriptor(f,'length');Object.defineProperty(f,'length',{value:11});"# = false := by kernel_rfl
theorem excluded_trailing : admitted r#"var f=function(a1,a2){};delete Function.prototype.length;delete f.length;f.length=14;var desc=Object.getOwnPropertyDescriptor(f,'length');assert.sameValue(desc.writable,true);assert.sameValue(desc.enumerable,true);assert.sameValue(desc.value,14);;"# = false := by kernel_rfl

#print axioms JsProof.Test262.FunctionScriptLength.Boundary.excluded_strict
#print axioms JsProof.Test262.FunctionScriptLength.Boundary.excluded_newline
#print axioms JsProof.Test262.FunctionScriptLength.Boundary.excluded_duplicate
#print axioms JsProof.Test262.FunctionScriptLength.Boundary.excluded_defaults
#print axioms JsProof.Test262.FunctionScriptLength.Boundary.excluded_exec
#print axioms JsProof.Test262.FunctionScriptLength.Boundary.excluded_local
#print axioms JsProof.Test262.FunctionScriptLength.Boundary.excluded_getter
#print axioms JsProof.Test262.FunctionScriptLength.Boundary.excluded_no_assert
#print axioms JsProof.Test262.FunctionScriptLength.Boundary.excluded_trailing

end JsProof.Test262.FunctionScriptLength.Boundary
