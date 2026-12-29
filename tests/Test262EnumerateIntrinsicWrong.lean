import Test262EnumerateIntrinsic
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.EnumerateIntrinsic.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := EnumerateIntrinsic.lexAll s | none
  let c ← EnumerateIntrinsic.parse ts
  return EnumerateIntrinsic.check c

theorem wrong_kind : checked r#"function Array(){}var own={z:false};var names=Object.getOwnPropertyNames(own);var mark=Object.prototype.toString.call(names);assert.sameValue(mark,'[object Object]');"# = some false := by kernel_rfl
theorem not_builtin : checked r#"var prior=Array;Array=function(){throw new Error('unexpected');};var data={k:1};var list=Object.keys(data);assert.sameValue(Object.prototype.toString.call(list),'[object Function]');"# = some false := by kernel_rfl

#print axioms JsProof.Test262.EnumerateIntrinsic.Wrong.wrong_kind
#print axioms JsProof.Test262.EnumerateIntrinsic.Wrong.not_builtin

end JsProof.Test262.EnumerateIntrinsic.Wrong
