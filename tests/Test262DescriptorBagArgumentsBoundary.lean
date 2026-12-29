import Test262DescriptorBagArguments
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DescriptorBagArguments.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := DescriptorBagArguments.lexAll s | return false
  return (DescriptorBagArguments.parse ts).isSome

theorem excluded_shadow : admitted r#"var store={};var run=function(a,store){arguments.value=8;Object.defineProperties(store,{amount:arguments});return store.amount===8;};assert(run(6));"# = false := by kernel_rfl
theorem excluded_invoke : admitted r#"var store={};var run=function(a,b){arguments.value=8;Object.defineProperties(store,{amount:arguments});return store.amount===8;};assert(other(6));"# = false := by kernel_rfl
theorem excluded_field : admitted r#"var store={};var run=function(a,b){arguments.length=8;Object.defineProperties(store,{amount:arguments});return store.amount===8;};assert(run(6));"# = false := by kernel_rfl
theorem excluded_bound : admitted r#"var store={};var run=function(a,b){arguments.value=8;Object.defineProperties(store,{amount:a});return store.amount===8;};assert(run(6));"# = false := by kernel_rfl
theorem excluded_newline : admitted r#"var store={};var run=function(a,b){arguments.value=8;Object.defineProperties(store,{amount:arguments});return
store.amount===8;};assert(run(6));"# = false := by kernel_rfl

#print axioms JsProof.Test262.DescriptorBagArguments.Boundary.excluded_shadow
#print axioms JsProof.Test262.DescriptorBagArguments.Boundary.excluded_invoke
#print axioms JsProof.Test262.DescriptorBagArguments.Boundary.excluded_field
#print axioms JsProof.Test262.DescriptorBagArguments.Boundary.excluded_bound
#print axioms JsProof.Test262.DescriptorBagArguments.Boundary.excluded_newline

end JsProof.Test262.DescriptorBagArguments.Boundary
