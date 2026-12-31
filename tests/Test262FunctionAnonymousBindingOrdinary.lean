import Test262FunctionAnonymousBinding
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.FunctionAnonymousBinding.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := FunctionAnonymousBinding.lexAll s | none
  let c ← FunctionAnonymousBinding.parse ts
  return FunctionAnonymousBinding.check c

theorem dynamic_label : checked r#"assert.sameValue(new Function("return typeof anonymous;")(),'undefined');"# = some true := by kernel_rfl
theorem nested_missing : checked r#"assert.sameValue(new Function("return function(){return typeof anonymous;}")()(),'undefined');"# = some true := by kernel_rfl
theorem named_closure : checked r#"assert.sameValue(new Function("return function anonymous(){return typeof anonymous}")()(),'function');"# = some true := by kernel_rfl
theorem still_named : checked r#"assert.sameValue(new Function("return function anonymous(){ eval(''); return typeof anonymous};")()(),'function');"# = some true := by kernel_rfl
theorem empty_direct : checked r#"assert.sameValue(new Function("return function(){eval('');return typeof anonymous}")()(),'undefined');"# = some true := by kernel_rfl
theorem fresh_scope : checked r#"assert.sameValue(new Function("return function anonymous(){return typeof anonymous}")()(),'function');assert.sameValue(new Function("return typeof anonymous;")(),'undefined');assert.sameValue(new Function("return function(){eval('');return typeof anonymous}")()(),'undefined');"# = some true := by kernel_rfl

#print axioms JsProof.Test262.FunctionAnonymousBinding.Ordinary.dynamic_label
#print axioms JsProof.Test262.FunctionAnonymousBinding.Ordinary.nested_missing
#print axioms JsProof.Test262.FunctionAnonymousBinding.Ordinary.named_closure
#print axioms JsProof.Test262.FunctionAnonymousBinding.Ordinary.still_named
#print axioms JsProof.Test262.FunctionAnonymousBinding.Ordinary.empty_direct
#print axioms JsProof.Test262.FunctionAnonymousBinding.Ordinary.fresh_scope

end JsProof.Test262.FunctionAnonymousBinding.Ordinary
