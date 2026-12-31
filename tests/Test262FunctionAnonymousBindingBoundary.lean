import Test262FunctionAnonymousBinding
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.FunctionAnonymousBinding.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := FunctionAnonymousBinding.lexAll s | return false
  return (FunctionAnonymousBinding.parse ts).isSome

theorem excluded_nonempty : admitted r#"assert.sameValue(new Function("return function(){eval('x');return typeof anonymous}")()(),'undefined');"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"assert.sameValue(new Function("return function(anonymous){return typeof anonymous;}")()(),'undefined');"# = false := by kernel_rfl
theorem excluded_local : admitted r#"assert.sameValue(new Function("var anonymous;return typeof anonymous;")(),'undefined');"# = false := by kernel_rfl
theorem excluded_return_asi : admitted r#"assert.sameValue(new Function("return\ntypeof anonymous;")(),'undefined');"# = false := by kernel_rfl
theorem excluded_other : admitted r#"assert.sameValue(new Function("return function(){return typeof name;}")()(),'undefined');"# = false := by kernel_rfl
theorem excluded_escaped : admitted r#"assert.sameValue(new Function("return function(){return typeof ano\x6eymous;}")()(),'undefined');"# = false := by kernel_rfl
theorem excluded_uninvoked : admitted r#"assert.sameValue(new Function("return function(){return typeof anonymous;}")(),'undefined');"# = false := by kernel_rfl
theorem excluded_surplus : admitted r#"assert.sameValue(new Function("return typeof anonymous;")()(),'undefined');"# = false := by kernel_rfl
theorem excluded_formals : admitted r#"assert.sameValue(new Function("a","return typeof anonymous;")(),'undefined');"# = false := by kernel_rfl
theorem excluded_suffix : admitted r#"assert.sameValue(new Function("return function anonymous(){ eval(''); return typeof anonymous};")()(),'function');0;"# = false := by kernel_rfl
theorem excluded_indirect : admitted r#"assert.sameValue(new Function("return function(){(0,eval)('');return typeof anonymous}")()(),'undefined');"# = false := by kernel_rfl
theorem excluded_over : admitted r#"assert.sameValue(new Function("return typeof anonymous;")(),'undefined');assert.sameValue(new Function("return typeof anonymous;")(),'undefined');assert.sameValue(new Function("return typeof anonymous;")(),'undefined');assert.sameValue(new Function("return typeof anonymous;")(),'undefined');assert.sameValue(new Function("return typeof anonymous;")(),'undefined');assert.sameValue(new Function("return typeof anonymous;")(),'undefined');assert.sameValue(new Function("return typeof anonymous;")(),'undefined');"# = false := by kernel_rfl

#print axioms JsProof.Test262.FunctionAnonymousBinding.Boundary.excluded_nonempty
#print axioms JsProof.Test262.FunctionAnonymousBinding.Boundary.excluded_shadow
#print axioms JsProof.Test262.FunctionAnonymousBinding.Boundary.excluded_local
#print axioms JsProof.Test262.FunctionAnonymousBinding.Boundary.excluded_return_asi
#print axioms JsProof.Test262.FunctionAnonymousBinding.Boundary.excluded_other
#print axioms JsProof.Test262.FunctionAnonymousBinding.Boundary.excluded_escaped
#print axioms JsProof.Test262.FunctionAnonymousBinding.Boundary.excluded_uninvoked
#print axioms JsProof.Test262.FunctionAnonymousBinding.Boundary.excluded_surplus
#print axioms JsProof.Test262.FunctionAnonymousBinding.Boundary.excluded_formals
#print axioms JsProof.Test262.FunctionAnonymousBinding.Boundary.excluded_suffix
#print axioms JsProof.Test262.FunctionAnonymousBinding.Boundary.excluded_indirect
#print axioms JsProof.Test262.FunctionAnonymousBinding.Boundary.excluded_over

end JsProof.Test262.FunctionAnonymousBinding.Boundary
