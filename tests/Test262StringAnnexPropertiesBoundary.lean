import Test262StringAnnexProperties
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringAnnexProperties.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem missing : accepted "verifyProperty(String.prototype,'substr',{configurable:true,enumerable:false});" = false := by kernel_rfl

theorem duplicate : accepted "verifyProperty(String.prototype,'substr',{writable:true,writable:true,configurable:true,enumerable:false});" = false := by kernel_rfl

theorem trailing : accepted "verifyProperty(String.prototype,'substr',{writable:true,configurable:true,enumerable:false});verifyProperty(String.prototype,'substr',{writable:true,configurable:true,enumerable:false});" = false := by kernel_rfl

theorem change : accepted "verifyProperty(String.prototype,'substr',{writable:true,configurable:true,enumerable:false});delete String.prototype.substr;" = false := by kernel_rfl

theorem callback : accepted "verifyProperty(String.prototype,'substr',{get writable(){return true;},configurable:true,enumerable:false});" = false := by kernel_rfl

end JsProof.Test262.StringAnnexProperties.Boundary

#print axioms JsProof.Test262.StringAnnexProperties.Boundary.missing
#print axioms JsProof.Test262.StringAnnexProperties.Boundary.duplicate
#print axioms JsProof.Test262.StringAnnexProperties.Boundary.trailing
#print axioms JsProof.Test262.StringAnnexProperties.Boundary.change
#print axioms JsProof.Test262.StringAnnexProperties.Boundary.callback
