import Test262FunctionDescriptor
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.FunctionDescriptor.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := FunctionDescriptor.lexAll s | return false
  return (FunctionDescriptor.parse ts).isSome

theorem excluded_invoked : admitted r#"var generated=Function("return 42;"); var prop=Object.getOwnPropertyDescriptor(generated,"absentKey"); assert.sameValue(prop,undefined);generated();"# = false := by kernel_rfl
theorem excluded_dynamic_more : admitted r#"var generated=Function("return 42; alert();"); var prop=Object.getOwnPropertyDescriptor(generated,"absentKey"); assert.sameValue(prop,undefined);"# = false := by kernel_rfl
theorem excluded_args : admitted r#"var generated=Function("return 42;"); var prop=Object.getOwnPropertyDescriptor(generated,"arguments"); assert.sameValue(prop,undefined);"# = false := by kernel_rfl
theorem excluded_caller : admitted r#"var generated=Function("return 42;"); var prop=Object.getOwnPropertyDescriptor(generated,"caller"); assert.sameValue(prop,undefined);"# = false := by kernel_rfl
theorem excluded_wrong_receiver : admitted r#"var sum=function(u,v){return u+v;}; sum[27]="marker"; var copy=Object.getOwnPropertyDescriptor(globalThis,"27"); assert.sameValue(copy.value,"marker","index");"# = false := by kernel_rfl
theorem excluded_not_add : admitted r#"var sum=function(u,v){return u+u;}; sum[27]="marker"; var copy=Object.getOwnPropertyDescriptor(sum,"27"); assert.sameValue(copy.value,"marker","index");"# = false := by kernel_rfl
theorem excluded_hoist : admitted r#"var sum=function(u,v){return u+v;}; sum[27]="marker"; var Object=Object.getOwnPropertyDescriptor(sum,"27"); assert.sameValue(copy.value,"marker","index");"# = false := by kernel_rfl

#print axioms JsProof.Test262.FunctionDescriptor.Boundary.excluded_invoked
#print axioms JsProof.Test262.FunctionDescriptor.Boundary.excluded_dynamic_more
#print axioms JsProof.Test262.FunctionDescriptor.Boundary.excluded_args
#print axioms JsProof.Test262.FunctionDescriptor.Boundary.excluded_caller
#print axioms JsProof.Test262.FunctionDescriptor.Boundary.excluded_wrong_receiver
#print axioms JsProof.Test262.FunctionDescriptor.Boundary.excluded_not_add
#print axioms JsProof.Test262.FunctionDescriptor.Boundary.excluded_hoist

private def mode (dynamic : Bool) (s : String) : Option Bool := do
  let .ok ts := FunctionDescriptor.lexAll s | none
  let p ← FunctionDescriptor.parse ts
  return FunctionDescriptor.check dynamic p

theorem fixed_missing : mode true r#"var generated=Function("return 42;"); var prop=Object.getOwnPropertyDescriptor(generated,"absentKey"); assert.sameValue(prop,undefined);"# = some true := by kernel_rfl
theorem unapproved : mode false r#"var generated=Function("return 42;"); var prop=Object.getOwnPropertyDescriptor(generated,"absentKey"); assert.sameValue(prop,undefined);"# = some false := by kernel_rfl
theorem overapproved : mode true r#"var sum=function(u,v){return u+v;}; sum[27]="marker"; var copy=Object.getOwnPropertyDescriptor(sum,"27"); assert.sameValue(copy.value,"marker","index");"# = some false := by kernel_rfl

#print axioms JsProof.Test262.FunctionDescriptor.Boundary.fixed_missing
#print axioms JsProof.Test262.FunctionDescriptor.Boundary.unapproved
#print axioms JsProof.Test262.FunctionDescriptor.Boundary.overapproved

end JsProof.Test262.FunctionDescriptor.Boundary
