import Test262FunctionClassThrow
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.FunctionClassThrow.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := FunctionClassThrow.lexAll s | none
  let c ← FunctionClassThrow.parse ts
  return FunctionClassThrow.check c

theorem wrong_site : checked r#"const realm=$262.createRealm(); const C=realm.global.eval('(class C {});'); const TE=realm.global.TypeError;assert.throws(TypeError,function(){ C(); });"# = some false := by kernel_rfl
theorem wrong_stage : checked r#"var C=$262.createRealm().global.eval('(class C extends Object {'+'constructor() {return false;}'+'});');assert.throws(ReferenceError,function(){ new C(); });"# = some false := by kernel_rfl
theorem bad_kind : checked r#"class C { /* synthetic */ } assert.throws(ReferenceError,function(){ C(); });"# = some false := by kernel_rfl
theorem unbound_result : checked r#"var C=$262.createRealm().global.eval('0,class extends Object { constructor(){ } };');assert.throws(TypeError,function(){ new C(); });"# = some false := by kernel_rfl

#print axioms JsProof.Test262.FunctionClassThrow.Wrong.wrong_site
#print axioms JsProof.Test262.FunctionClassThrow.Wrong.wrong_stage
#print axioms JsProof.Test262.FunctionClassThrow.Wrong.bad_kind
#print axioms JsProof.Test262.FunctionClassThrow.Wrong.unbound_result

end JsProof.Test262.FunctionClassThrow.Wrong
