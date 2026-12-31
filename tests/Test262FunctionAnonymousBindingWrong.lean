import Test262FunctionAnonymousBinding
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.FunctionAnonymousBinding.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := FunctionAnonymousBinding.lexAll s | none
  let c ← FunctionAnonymousBinding.parse ts
  return FunctionAnonymousBinding.check c

theorem bad_label : checked r#"assert.sameValue(new Function("return typeof anonymous;")(),'function');"# = some false := by kernel_rfl
theorem bad_inner : checked r#"assert.sameValue(new Function("return function anonymous(){return typeof anonymous}")()(),'undefined');"# = some false := by kernel_rfl
theorem bad_eval : checked r#"assert.sameValue(new Function("return function(){eval('');return typeof anonymous}")()(),'string');"# = some false := by kernel_rfl
theorem bad_late : checked r#"assert.sameValue(new Function("return function anonymous(){ eval(''); return typeof anonymous};")()(),'function');assert.sameValue(new Function("return function(){return typeof anonymous;}")()(),'object');"# = some false := by kernel_rfl

#print axioms JsProof.Test262.FunctionAnonymousBinding.Wrong.bad_label
#print axioms JsProof.Test262.FunctionAnonymousBinding.Wrong.bad_inner
#print axioms JsProof.Test262.FunctionAnonymousBinding.Wrong.bad_eval
#print axioms JsProof.Test262.FunctionAnonymousBinding.Wrong.bad_late

end JsProof.Test262.FunctionAnonymousBinding.Wrong
