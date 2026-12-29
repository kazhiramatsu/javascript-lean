import Test262DescriptorBagArguments
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DescriptorBagArguments.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := DescriptorBagArguments.lexAll s | none
  let c ← DescriptorBagArguments.parse ts
  return DescriptorBagArguments.check false c

theorem single : checked r#"var store={};var run=function(a,b){arguments.value=8;Object.defineProperties(store,{amount:arguments});return store.amount===8;};assert(run(6));"# = some true := by kernel_rfl
theorem getter_visible : checked r#"var store={};var run=function(a,b){arguments.get=function(){return true;};Object.defineProperties(store,{amount:arguments});return store.amount===true;};assert(run(), 'yes');"# = some true := by kernel_rfl

#print axioms JsProof.Test262.DescriptorBagArguments.Ordinary.single
#print axioms JsProof.Test262.DescriptorBagArguments.Ordinary.getter_visible

end JsProof.Test262.DescriptorBagArguments.Ordinary
