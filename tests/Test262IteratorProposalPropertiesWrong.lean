import Test262IteratorProposalProperties
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorProposalProperties.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := JsProof.Values.Source.lexAll s | none
  let c ← JsProof.Test262.Properties.parse ts
  return IteratorProposalProperties.check c

theorem wrong_key : checked r#"verifyProperty(Iterator.prototype['includes'],'name',{configurable:true,writable:false,value:'chunks',enumerable:false});"# = some false := by kernel_rfl
theorem optional : checked r#"verifyProperty(Iterator.prototype.windows,'length',{value:2,enumerable:false,writable:false,configurable:true});"# = some false := by kernel_rfl
theorem writable : checked r#"verifyProperty(Iterator.prototype,'chunks',{enumerable:false,configurable:true,writable:false});"# = some false := by kernel_rfl
theorem unknown : checked r#"verifyProperty(Iterator.prototype,'map',{enumerable:false,configurable:true,writable:true});"# = some false := by kernel_rfl

#print axioms JsProof.Test262.IteratorProposalProperties.Wrong.wrong_key
#print axioms JsProof.Test262.IteratorProposalProperties.Wrong.optional
#print axioms JsProof.Test262.IteratorProposalProperties.Wrong.writable
#print axioms JsProof.Test262.IteratorProposalProperties.Wrong.unknown

end JsProof.Test262.IteratorProposalProperties.Wrong
