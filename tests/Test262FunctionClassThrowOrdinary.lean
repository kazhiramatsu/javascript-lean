import Test262FunctionClassThrow
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.FunctionClassThrow.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := FunctionClassThrow.lexAll s | none
  let c ← FunctionClassThrow.parse ts
  return FunctionClassThrow.check c

theorem local_class : checked r#"class C { /* synthetic */ } assert.throws(TypeError,function(){ C(); });"# = some true := by kernel_rfl
theorem foreign_default : checked r#"const realm=$262.createRealm(); const C=realm.global.eval('(class C {});'); const TE=realm.global.TypeError;assert.throws(TE,function(){ C(); });"# = some true := by kernel_rfl
theorem primitive : checked r#"var C=$262.createRealm().global.eval('(class C extends Object {'+'constructor() {return false;}'+'});');assert.throws(TypeError,function(){ new C(); });"# = some true := by kernel_rfl
theorem bare_return : checked r#"var C=$262.createRealm().global.eval('0,class extends Object { constructor(){return;} }');assert.throws(ReferenceError,function(){ new C(); });"# = some true := by kernel_rfl
theorem empty_body : checked r#"var C=$262.createRealm().global.eval('0,class extends Object { constructor(){ } };');assert.throws(ReferenceError,function(){ new C(); });"# = some true := by kernel_rfl
theorem void_return : checked r#"var C=$262.createRealm().global.eval('0,class extends Object { constructor(){return void 0;} }');assert.throws(ReferenceError,function(){ new C(); });"# = some true := by kernel_rfl

#print axioms JsProof.Test262.FunctionClassThrow.Ordinary.local_class
#print axioms JsProof.Test262.FunctionClassThrow.Ordinary.foreign_default
#print axioms JsProof.Test262.FunctionClassThrow.Ordinary.primitive
#print axioms JsProof.Test262.FunctionClassThrow.Ordinary.bare_return
#print axioms JsProof.Test262.FunctionClassThrow.Ordinary.empty_body
#print axioms JsProof.Test262.FunctionClassThrow.Ordinary.void_return

end JsProof.Test262.FunctionClassThrow.Ordinary
