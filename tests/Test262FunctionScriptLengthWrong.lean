import Test262FunctionScriptLength
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.FunctionScriptLength.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := FunctionScriptLength.lexAll s | none
  let c ← FunctionScriptLength.parse ts
  return FunctionScriptLength.check c

theorem snapshot_live : checked r#"var f=function(a1,a2){};var desc=Object.getOwnPropertyDescriptor(f,'length');Object.defineProperty(f,'length',{value:11});assert.sameValue(desc.value,11);"# = some false := by kernel_rfl
theorem shared_fresh : checked r#"function mkfun(){function fun(a1,a2,a3){}return fun;}var h=mkfun();var g=mkfun();delete g.length;assert.sameValue(h.length,0);"# = some false := by kernel_rfl
theorem writable : checked r#"var f=function(a1,a2){};Object.defineProperty(f,'length',{value:11});var desc=Object.getOwnPropertyDescriptor(f,'length');assert.sameValue(desc.writable,true);"# = some false := by kernel_rfl
theorem shadowed : checked r#"var f=function(a1,a2){};delete f.length;f.length=20;assert.sameValue(f.length,20);"# = some false := by kernel_rfl
theorem missing : checked r#"var f=function(a1,a2){};delete Function.prototype.length;delete f.length;assert.sameValue('length' in f,true);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.FunctionScriptLength.Wrong.snapshot_live
#print axioms JsProof.Test262.FunctionScriptLength.Wrong.shared_fresh
#print axioms JsProof.Test262.FunctionScriptLength.Wrong.writable
#print axioms JsProof.Test262.FunctionScriptLength.Wrong.shadowed
#print axioms JsProof.Test262.FunctionScriptLength.Wrong.missing

end JsProof.Test262.FunctionScriptLength.Wrong
