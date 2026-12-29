import Test262DescriptorBagArguments
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DescriptorBagArguments.Helper

private def checked (s : String) : Option Bool := do
  let .ok ts := DescriptorBagArguments.lexAll s | none
  let c ← DescriptorBagArguments.parse ts
  return DescriptorBagArguments.check true c

theorem attributes : checked r#"var store={};var run=function(a,b){arguments.writable=true;Object.defineProperties(store,{amount:arguments});verifyProperty(store,'amount',{writable:true});};run(7);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.DescriptorBagArguments.Helper.attributes

end JsProof.Test262.DescriptorBagArguments.Helper
