import Test262FunctionClassThrow
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.FunctionClassThrow.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := FunctionClassThrow.lexAll s | return false
  return (FunctionClassThrow.parse ts).isSome

theorem excluded_missing_alias : admitted r#"var C=$262.createRealm().global.eval('(class C extends Object {'+'constructor() {return false;}'+'});');assert.throws(TE,function(){ new C(); });"# = false := by kernel_rfl
theorem excluded_typo : admitted r#"class C { /* synthetic */ } assert.throws(TypeError,function(){ x(); });"# = false := by kernel_rfl
theorem excluded_nested : admitted r#"var C=$262.createRealm().global.eval('(class C extends Object {'+'constructor() {return eval(7);}'+'});');assert.throws(TypeError,function(){ new C(); });"# = false := by kernel_rfl
theorem excluded_has_super : admitted r#"var C=$262.createRealm().global.eval('(class C extends Object {'+'constructor() {super();}'+'});');assert.throws(TypeError,function(){ new C(); });"# = false := by kernel_rfl
theorem excluded_custom_parent : admitted r#"var C=$262.createRealm().global.eval('(class C extends Error {'+'constructor() {return false;}'+'});');assert.throws(TypeError,function(){ new C(); });"# = false := by kernel_rfl
theorem excluded_extra_statement : admitted r#"const realm=$262.createRealm(); const C=realm.global.eval('(class C {});'); const TE=realm.global.TypeError;assert.throws(TE,function(){ C(); });C();"# = false := by kernel_rfl
theorem excluded_not_indirect : admitted r#"const realm=$262.createRealm(); const C=eval('(class C {});'); const TE=realm.global.TypeError;assert.throws(TE,function(){ C(); });"# = false := by kernel_rfl
theorem excluded_newline : admitted r#"var C=$262.createRealm().global.eval('(class C extends Object {'+'constructor() {return\nfalse;}'+'});');assert.throws(TypeError,function(){ new C(); });"# = false := by kernel_rfl
theorem excluded_dynamic : admitted r#"const realm=$262.createRealm(); const C=realm.global.eval(text); const TE=realm.global.TypeError;assert.throws(TE,function(){ C(); });"# = false := by kernel_rfl
theorem excluded_wrong_call : admitted r#"class C { /* synthetic */ } assert.throws(TypeError,function(){ new C(); });"# = false := by kernel_rfl
theorem excluded_self : admitted r#"var C=$262.createRealm().global.eval('0,class extends Object { constructor(){ this; } };');assert.throws(ReferenceError,function(){ new C(); });"# = false := by kernel_rfl

#print axioms JsProof.Test262.FunctionClassThrow.Boundary.excluded_missing_alias
#print axioms JsProof.Test262.FunctionClassThrow.Boundary.excluded_typo
#print axioms JsProof.Test262.FunctionClassThrow.Boundary.excluded_nested
#print axioms JsProof.Test262.FunctionClassThrow.Boundary.excluded_has_super
#print axioms JsProof.Test262.FunctionClassThrow.Boundary.excluded_custom_parent
#print axioms JsProof.Test262.FunctionClassThrow.Boundary.excluded_extra_statement
#print axioms JsProof.Test262.FunctionClassThrow.Boundary.excluded_not_indirect
#print axioms JsProof.Test262.FunctionClassThrow.Boundary.excluded_newline
#print axioms JsProof.Test262.FunctionClassThrow.Boundary.excluded_dynamic
#print axioms JsProof.Test262.FunctionClassThrow.Boundary.excluded_wrong_call
#print axioms JsProof.Test262.FunctionClassThrow.Boundary.excluded_self

end JsProof.Test262.FunctionClassThrow.Boundary
