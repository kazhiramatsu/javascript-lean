import Test262DynamicLength
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DynamicLength.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := DynamicLength.lexAll s | none
  let c ← DynamicLength.parse ts
  return DynamicLength.check false c

theorem forgot_duplicate : checked r#"var worker=new Function("first,second","first",""); assert(worker.hasOwnProperty("length")); assert.sameValue(worker.length,2);"# = some false := by kernel_rfl
theorem assume_zero_missing : checked r#"var worker=new Function("first,second","first",""); assert(worker.hasOwnProperty("length")); assert(delete worker.length); assert(!worker.hasOwnProperty("length")); assert.notSameValue(worker.length,0);"# = some false := by kernel_rfl
theorem own_after_deletion : checked r#"var worker=new Function("first,second","first",""); assert(worker.hasOwnProperty("length")); assert(delete worker.length); assert(worker.hasOwnProperty("length")); assert.notSameValue(worker.length,11);"# = some false := by kernel_rfl
theorem expected_visible : checked r#"var worker=new Function("first,second","first",""); assert(worker.hasOwnProperty("length")); for(var k in worker){if(k=="length"){var found=true;}} assert(found);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.DynamicLength.Wrong.forgot_duplicate
#print axioms JsProof.Test262.DynamicLength.Wrong.assume_zero_missing
#print axioms JsProof.Test262.DynamicLength.Wrong.own_after_deletion
#print axioms JsProof.Test262.DynamicLength.Wrong.expected_visible

end JsProof.Test262.DynamicLength.Wrong
