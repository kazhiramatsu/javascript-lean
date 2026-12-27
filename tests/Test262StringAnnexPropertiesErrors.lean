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

theorem errors_writable : checked r#"verifyProperty(String.prototype,'substr',{writable:false,configurable:true,enumerable:false});"# = some false := by kernel_rfl

theorem errors_configure : checked r#"verifyProperty(String.prototype.substr,'name',{value:'substr',configurable:false,enumerable:false,writable:false});"# = some false := by kernel_rfl

theorem errors_length : checked r#"verifyProperty(String.prototype.substr,'length',{value:1,configurable:true,enumerable:false,writable:false});"# = some false := by kernel_rfl

theorem errors_name : checked r#"verifyProperty(String.prototype.substr,'name',{value:'substring',configurable:true,enumerable:false,writable:false});"# = some false := by kernel_rfl

end JsProof.Test262.StringAnnexProperties.Controls

#print axioms JsProof.Test262.StringAnnexProperties.Controls.errors_writable
#print axioms JsProof.Test262.StringAnnexProperties.Controls.errors_configure
#print axioms JsProof.Test262.StringAnnexProperties.Controls.errors_length
#print axioms JsProof.Test262.StringAnnexProperties.Controls.errors_name
