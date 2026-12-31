import Test262FunctionScriptLength
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.FunctionScriptLength.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := FunctionScriptLength.lexAll s | none
  let c ← FunctionScriptLength.parse ts
  return FunctionScriptLength.check c

theorem snapshot : checked r#"var f=function(a1,a2){};var desc=Object.getOwnPropertyDescriptor(f,'length');Object.defineProperty(f,'length',{value:11});assert.sameValue(desc.value,2);assert.sameValue(f.length,11);"# = some true := by kernel_rfl
theorem fresh : checked r#"function mkfun(){function fun(a1,a2,a3){}return fun;}var h=mkfun();var g=mkfun();delete g.length;assert.sameValue(h.length,3);assert.sameValue(g.length,0);assert.sameValue(mkfun().length,3);"# = some true := by kernel_rfl
theorem assignment : checked r#"var f=function(a1,a2){};delete Function.prototype.length;delete f.length;f.length=14;var desc=Object.getOwnPropertyDescriptor(f,'length');assert.sameValue(desc.writable,true);assert.sameValue(desc.enumerable,true);assert.sameValue(desc.value,14);"# = some true := by kernel_rfl
theorem restore : checked r#"var f=function(a1,a2){};delete Function.prototype.length;delete f.length;f.length=14;Object.defineProperty(Function.prototype,'length',{value:6,configurable:true});delete f.length;f.length=20;assert.sameValue(f.length,6);assert.sameValue(f.hasOwnProperty('length'),false);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.FunctionScriptLength.Ordinary.snapshot
#print axioms JsProof.Test262.FunctionScriptLength.Ordinary.fresh
#print axioms JsProof.Test262.FunctionScriptLength.Ordinary.assignment
#print axioms JsProof.Test262.FunctionScriptLength.Ordinary.restore

end JsProof.Test262.FunctionScriptLength.Ordinary
