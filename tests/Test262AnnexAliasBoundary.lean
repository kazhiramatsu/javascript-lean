import Test262AnnexAlias
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.AnnexAlias.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := AnnexAlias.lexAll s | return false
  return (AnnexAlias.parse ts).isSome

theorem excluded_call : admitted r#"assert.sameValue( Date.prototype.toUTCString(), Date.prototype.toGMTString );"# = false := by kernel_rfl
theorem excluded_object : admitted r#"assert.sameValue( Date.prototype.trimStart, Date.prototype.trimLeft );"# = false := by kernel_rfl
theorem excluded_root : admitted r#"assert.sameValue( String.trimRight, String.prototype.trimEnd );"# = false := by kernel_rfl
theorem excluded_prototype : admitted r#"assert.sameValue( String.__proto__.trimEnd, String.prototype.trimRight );"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"const Date = String; assert.sameValue( Date.prototype.toUTCString, Date.prototype.toGMTString );"# = false := by kernel_rfl
theorem excluded_trailing : admitted r#"assert.sameValue( String.prototype.trimStart, String.prototype.trimLeft ); throw 0;"# = false := by kernel_rfl

#print axioms JsProof.Test262.AnnexAlias.Boundary.excluded_call
#print axioms JsProof.Test262.AnnexAlias.Boundary.excluded_object
#print axioms JsProof.Test262.AnnexAlias.Boundary.excluded_root
#print axioms JsProof.Test262.AnnexAlias.Boundary.excluded_prototype
#print axioms JsProof.Test262.AnnexAlias.Boundary.excluded_shadow
#print axioms JsProof.Test262.AnnexAlias.Boundary.excluded_trailing

end JsProof.Test262.AnnexAlias.Boundary
