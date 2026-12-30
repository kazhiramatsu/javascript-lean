import Test262MethodTraitProbe
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.MethodTraitProbe.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := MethodTraitProbe.lexAll s | none
  let c ← MethodTraitProbe.parse ts
  return MethodTraitProbe.check c

theorem unexpected_helper : checked r#"assert.sameValue(RegExp.prototype.toString.prototype,undefined);assert.sameValue(isConstructor(RegExp.prototype.toString),true);"# = some false := by kernel_rfl
theorem unexpected_instance : checked r#"var __F0=RegExp.prototype.toString;try{var __held=new __F0;throw new Test262Error("created " + (__held));}catch(ex){assert.sameValue(ex instanceof TypeError,false,"native");}assert.sameValue(isConstructor(RegExp.prototype.toString),false,"probe");"# = some false := by kernel_rfl
theorem after_catch : checked r#"var __F0=RegExp.prototype.toString;try{var __held=new __F0;throw new Test262Error("created " + (__held));}catch(ex){assert.sameValue(ex instanceof TypeError,true,"native");}assert.sameValue(isConstructor(RegExp.prototype.toString),true,"probe");"# = some false := by kernel_rfl

#print axioms JsProof.Test262.MethodTraitProbe.Wrong.unexpected_helper
#print axioms JsProof.Test262.MethodTraitProbe.Wrong.unexpected_instance
#print axioms JsProof.Test262.MethodTraitProbe.Wrong.after_catch

end JsProof.Test262.MethodTraitProbe.Wrong
