import Test262EnumerateIntrinsic
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.EnumerateIntrinsic.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := EnumerateIntrinsic.lexAll s | return false
  return (EnumerateIntrinsic.parse ts).isSome

theorem excluded_wrong_target : admitted r#"function Array(){}var own={z:false};var names=Object.getOwnPropertyNames(own);var mark=Object.prototype.toString.call(own);assert.sameValue(mark,'[object Array]');"# = false := by kernel_rfl
theorem excluded_ordinary_call : admitted r#"var prior=Array;Array=function(){throw new Error('unexpected');};var data={k:1};var list=new Array();assert.sameValue(Object.prototype.toString.call(list),'[object Array]');"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"var prior=Array;Array=function(){throw new Error('unexpected');};var prior={k:1};var list=Object.keys(prior);assert.sameValue(Object.prototype.toString.call(list),'[object Array]');"# = false := by kernel_rfl
theorem excluded_arbitrary : admitted r#"function Array(){}var own={z:Array()};var names=Object.getOwnPropertyNames(own);var mark=Object.prototype.toString.call(names);assert.sameValue(mark,'[object Array]');"# = false := by kernel_rfl
theorem excluded_hidden_body : admitted r#"var prior=Array;Array=function(){throw
new Error('unexpected');};var data={k:1};var list=Object.keys(data);assert.sameValue(Object.prototype.toString.call(list),'[object Array]');"# = false := by kernel_rfl

#print axioms JsProof.Test262.EnumerateIntrinsic.Boundary.excluded_wrong_target
#print axioms JsProof.Test262.EnumerateIntrinsic.Boundary.excluded_ordinary_call
#print axioms JsProof.Test262.EnumerateIntrinsic.Boundary.excluded_shadow
#print axioms JsProof.Test262.EnumerateIntrinsic.Boundary.excluded_arbitrary
#print axioms JsProof.Test262.EnumerateIntrinsic.Boundary.excluded_hidden_body

end JsProof.Test262.EnumerateIntrinsic.Boundary
