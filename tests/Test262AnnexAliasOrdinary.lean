import Test262AnnexAlias
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.AnnexAlias.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := AnnexAlias.lexAll s | none
  let c ← AnnexAlias.parse ts
  return AnnexAlias.check c

theorem from_left : checked r#"assert.sameValue( String.prototype.trimStart, String.prototype.trimLeft );"# = some true := by kernel_rfl
theorem from_right : checked r#"assert.sameValue( String.prototype.trimEnd, String.prototype.trimRight );"# = some true := by kernel_rfl
theorem from_utc : checked r#"assert.sameValue( Date.prototype.toUTCString, Date.prototype.toGMTString );"# = some true := by kernel_rfl

#print axioms JsProof.Test262.AnnexAlias.Ordinary.from_left
#print axioms JsProof.Test262.AnnexAlias.Ordinary.from_right
#print axioms JsProof.Test262.AnnexAlias.Ordinary.from_utc

end JsProof.Test262.AnnexAlias.Ordinary
