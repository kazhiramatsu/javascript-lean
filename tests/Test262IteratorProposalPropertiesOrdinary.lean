import Test262IteratorProposalProperties
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorProposalProperties.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := JsProof.Values.Source.lexAll s | none
  let c ← JsProof.Test262.Properties.parse ts
  return IteratorProposalProperties.check c

theorem method_name : checked r#"verifyProperty(Iterator.prototype['includes'],'name',{configurable:true,writable:false,value:'includes',enumerable:false});"# = some true := by kernel_rfl
theorem formal_length : checked r#"verifyProperty(Iterator.prototype.windows,'length',{value:1,enumerable:false,writable:false,configurable:true});"# = some true := by kernel_rfl
theorem owner : checked r#"verifyProperty(Iterator.prototype,'chunks',{enumerable:false,configurable:true,writable:true});"# = some true := by kernel_rfl

#print axioms JsProof.Test262.IteratorProposalProperties.Ordinary.method_name
#print axioms JsProof.Test262.IteratorProposalProperties.Ordinary.formal_length
#print axioms JsProof.Test262.IteratorProposalProperties.Ordinary.owner

end JsProof.Test262.IteratorProposalProperties.Ordinary
