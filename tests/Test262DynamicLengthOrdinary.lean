import Test262DynamicLength
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DynamicLength.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := DynamicLength.lexAll s | none
  let c ← DynamicLength.parse ts
  return DynamicLength.check false c

theorem new_duplicate : checked r#"var worker=new Function("first,second","first",""); assert(worker.hasOwnProperty("length")); assert.sameValue(worker.length,3);"# = some true := by kernel_rfl
theorem inherited : checked r#"var worker=new Function("first,second","first",""); assert(worker.hasOwnProperty("length")); assert(delete worker.length); assert(!worker.hasOwnProperty("length")); assert.notSameValue(worker.length,11);"# = some true := by kernel_rfl
theorem hidden_field : checked r#"var worker=new Function("first,second","first",""); assert(worker.hasOwnProperty("length")); for(var k in worker){if(k=="length"){var found=true;}} assert(!found);"# = some true := by kernel_rfl
theorem ungrouped : checked r#"var worker=Function("x,y","z,t",null); assert(worker.hasOwnProperty("length")); assert.sameValue(worker.length,4);"# = some true := by kernel_rfl
theorem zero_arity : checked r#"var worker=Function(); assert(worker.hasOwnProperty("length")); assert.sameValue(worker.length,0);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.DynamicLength.Ordinary.new_duplicate
#print axioms JsProof.Test262.DynamicLength.Ordinary.inherited
#print axioms JsProof.Test262.DynamicLength.Ordinary.hidden_field
#print axioms JsProof.Test262.DynamicLength.Ordinary.ungrouped
#print axioms JsProof.Test262.DynamicLength.Ordinary.zero_arity

end JsProof.Test262.DynamicLength.Ordinary
