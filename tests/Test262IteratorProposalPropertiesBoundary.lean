import Test262IteratorProposalProperties
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorProposalProperties.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := JsProof.Values.Source.lexAll s | return false
  return (JsProof.Test262.Properties.parse ts).isSome

theorem excluded_extra : admitted r#"verifyProperty(Iterator.prototype,'chunks',{enumerable:false,configurable:true,writable:true});verifyProperty(Iterator.prototype,'chunks',{enumerable:false,configurable:true,writable:true});"# = false := by kernel_rfl
theorem excluded_accessor : admitted r#"verifyProperty(Iterator.prototype['includes'],'name',{configurable:true,get writable(){return false;},value:'includes',enumerable:false});"# = false := by kernel_rfl
theorem excluded_repeated : admitted r#"verifyProperty(Iterator.prototype,'chunks',{enumerable:false,enumerable:true,configurable:true,writable:true});"# = false := by kernel_rfl
theorem excluded_missing : admitted r#"verifyProperty(Iterator.prototype.windows,'length',{value:1,enumerable:false,configurable:true});"# = false := by kernel_rfl
theorem excluded_computed : admitted r#"verifyProperty(Iterator.prototype,f(),{enumerable:false,configurable:true,writable:true});"# = false := by kernel_rfl

#print axioms JsProof.Test262.IteratorProposalProperties.Boundary.excluded_extra
#print axioms JsProof.Test262.IteratorProposalProperties.Boundary.excluded_accessor
#print axioms JsProof.Test262.IteratorProposalProperties.Boundary.excluded_repeated
#print axioms JsProof.Test262.IteratorProposalProperties.Boundary.excluded_missing
#print axioms JsProof.Test262.IteratorProposalProperties.Boundary.excluded_computed

end JsProof.Test262.IteratorProposalProperties.Boundary
