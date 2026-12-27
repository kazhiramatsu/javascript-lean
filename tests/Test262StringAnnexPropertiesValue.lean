import Test262StringAnnexProperties
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StringAnnexProperties.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem value_method : checked r#"verifyProperty(String.prototype,'substr',{writable:true,configurable:true,enumerable:false});"# = some true := by kernel_rfl

theorem value_length : checked r#"verifyProperty(String.prototype.substr,'length',{value:2,configurable:true,enumerable:false,writable:false});"# = some true := by kernel_rfl

theorem value_name : checked r#"verifyProperty(String.prototype.substr,'name',{value:'substr',configurable:true,enumerable:false,writable:false});"# = some true := by kernel_rfl

theorem value_indirect : checked r#"verifyProperty(String.prototype['substr'],'name',{value:'substr',configurable:true,enumerable:false,writable:false});"# = some true := by kernel_rfl

end JsProof.Test262.StringAnnexProperties.Controls

#print axioms JsProof.Test262.StringAnnexProperties.Controls.value_method
#print axioms JsProof.Test262.StringAnnexProperties.Controls.value_length
#print axioms JsProof.Test262.StringAnnexProperties.Controls.value_name
#print axioms JsProof.Test262.StringAnnexProperties.Controls.value_indirect
