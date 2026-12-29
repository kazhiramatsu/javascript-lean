import Test262FunctionDescriptor
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.FunctionDescriptor.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := FunctionDescriptor.lexAll s | none
  let c ← FunctionDescriptor.parse ts
  return FunctionDescriptor.check false c

theorem wrong_text : checked r#"var sum=function(u,v){return u+v;}; sum[27]="other"; var copy=Object.getOwnPropertyDescriptor(sum,"27"); assert.sameValue(copy.value,"marker","index");"# = some false := by kernel_rfl
theorem unexpected_name : checked r#"var sum=function(u,v){return u+v;}; sum[27]="marker"; var copy=Object.getOwnPropertyDescriptor(sum,"name"); assert.sameValue(copy.value,"marker","index");"# = some false := by kernel_rfl

#print axioms JsProof.Test262.FunctionDescriptor.Wrong.wrong_text
#print axioms JsProof.Test262.FunctionDescriptor.Wrong.unexpected_name

end JsProof.Test262.FunctionDescriptor.Wrong
