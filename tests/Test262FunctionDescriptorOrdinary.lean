import Test262FunctionDescriptor
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.FunctionDescriptor.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := FunctionDescriptor.lexAll s | none
  let c ← FunctionDescriptor.parse ts
  return FunctionDescriptor.check false c

theorem own_index : checked r#"var sum=function(u,v){return u+v;}; sum[27]="marker"; var copy=Object.getOwnPropertyDescriptor(sum,"27"); assert.sameValue(copy.value,"marker","index");"# = some true := by kernel_rfl
theorem missing : checked r#"var sum=function(u,v){return u+v;}; sum[27]="marker"; var copy=Object.getOwnPropertyDescriptor(sum,"unused"); assert.sameValue(copy,undefined);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.FunctionDescriptor.Ordinary.own_index
#print axioms JsProof.Test262.FunctionDescriptor.Ordinary.missing

end JsProof.Test262.FunctionDescriptor.Ordinary
