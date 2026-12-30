import Test262MethodTraitProbe
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.MethodTraitProbe.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := MethodTraitProbe.lexAll s | none
  let c ← MethodTraitProbe.parse ts
  return MethodTraitProbe.check c

theorem direct : checked r#"assert.sameValue(RegExp.prototype.toString.prototype,undefined);assert.sameValue(isConstructor(RegExp.prototype.toString),false);"# = some true := by kernel_rfl
theorem caught : checked r#"var __F0=RegExp.prototype.toString;try{var __held=new __F0;throw new Test262Error("created " + (__held));}catch(ex){assert.sameValue(ex instanceof TypeError,true,"native");}assert.sameValue(isConstructor(RegExp.prototype.toString),false,"probe");"# = some true := by kernel_rfl
theorem static_case : checked r#"assert.sameValue(Object.assign.prototype,undefined);assert.sameValue(isConstructor(Object.assign),false);"# = some true := by kernel_rfl
theorem borrow : checked r#"var A=String.prototype.trim;try{var __held=new A;throw new Test262Error("created " + (__held));}catch(ex){assert.sameValue(ex instanceof TypeError,true,"native");}assert.sameValue(isConstructor(String.prototype.trim),false,"probe");"# = some true := by kernel_rfl

#print axioms JsProof.Test262.MethodTraitProbe.Ordinary.direct
#print axioms JsProof.Test262.MethodTraitProbe.Ordinary.caught
#print axioms JsProof.Test262.MethodTraitProbe.Ordinary.static_case
#print axioms JsProof.Test262.MethodTraitProbe.Ordinary.borrow

end JsProof.Test262.MethodTraitProbe.Ordinary
