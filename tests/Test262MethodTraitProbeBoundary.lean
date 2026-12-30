import Test262MethodTraitProbe
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.MethodTraitProbe.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := MethodTraitProbe.lexAll s | return false
  return (MethodTraitProbe.parse ts).isSome

theorem excluded_unknown : admitted r#"assert.sameValue(RegExp.prototype.imaginary.prototype,undefined);assert.sameValue(isConstructor(RegExp.prototype.imaginary),false);"# = false := by kernel_rfl
theorem excluded_changed : admitted r#"assert.sameValue(RegExp.prototype.toString.prototype,undefined);assert.sameValue(isConstructor(RegExp.prototype.test),false);"# = false := by kernel_rfl
theorem excluded_ctor : admitted r#"assert.sameValue(RegExp.prototype.constructor.prototype,undefined);assert.sameValue(isConstructor(RegExp.prototype.constructor),false);"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"var isConstructor=RegExp.prototype.test;try{var __held=new isConstructor;throw new Test262Error("created " + (__held));}catch(ex){assert.sameValue(ex instanceof TypeError,true,"native");}assert.sameValue(isConstructor(RegExp.prototype.test),false,"probe");"# = false := by kernel_rfl
theorem excluded_global : admitted r#"var __F0=RegExp.prototype.toString;try{var RegExp=new __F0;throw new Test262Error("created " + (RegExp));}catch(ex){assert.sameValue(ex instanceof TypeError,true,"native");}assert.sameValue(isConstructor(RegExp.prototype.toString),false,"probe");"# = false := by kernel_rfl
theorem excluded_restricted : admitted r#"var __F0=RegExp.prototype.toString;try{var __held=new __F0;throw
new Test262Error("created " + (__held));}catch(ex){assert.sameValue(ex instanceof TypeError,true,"native");}assert.sameValue(isConstructor(RegExp.prototype.toString),false,"probe");"# = false := by kernel_rfl
theorem excluded_alias : admitted r#"var __F0=RegExp.prototype.toString;try{var __held=new other;throw new Test262Error("created " + (__held));}catch(ex){assert.sameValue(ex instanceof TypeError,true,"native");}assert.sameValue(isConstructor(RegExp.prototype.toString),false,"probe");"# = false := by kernel_rfl
theorem excluded_suffix : admitted r#"assert.sameValue(Object.assign.prototype,undefined);assert.sameValue(isConstructor(Object.assign),false);x();"# = false := by kernel_rfl

#print axioms JsProof.Test262.MethodTraitProbe.Boundary.excluded_unknown
#print axioms JsProof.Test262.MethodTraitProbe.Boundary.excluded_changed
#print axioms JsProof.Test262.MethodTraitProbe.Boundary.excluded_ctor
#print axioms JsProof.Test262.MethodTraitProbe.Boundary.excluded_shadow
#print axioms JsProof.Test262.MethodTraitProbe.Boundary.excluded_global
#print axioms JsProof.Test262.MethodTraitProbe.Boundary.excluded_restricted
#print axioms JsProof.Test262.MethodTraitProbe.Boundary.excluded_alias
#print axioms JsProof.Test262.MethodTraitProbe.Boundary.excluded_suffix

end JsProof.Test262.MethodTraitProbe.Boundary
