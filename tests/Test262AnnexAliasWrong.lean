import Test262AnnexAlias
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.AnnexAlias.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := AnnexAlias.lexAll s | none
  let c ← AnnexAlias.parse ts
  return AnnexAlias.check c

theorem different_functions : checked r#"assert.sameValue( String.prototype.trimLeft, String.prototype.trimRight );"# = some false := by kernel_rfl
theorem different_roots : checked r#"assert.sameValue( String.prototype.trimRight, Date.prototype.toGMTString );"# = some false := by kernel_rfl
theorem canonicals : checked r#"assert.sameValue( String.prototype.trimStart, String.prototype.trimEnd );"# = some false := by kernel_rfl

#print axioms JsProof.Test262.AnnexAlias.Wrong.different_functions
#print axioms JsProof.Test262.AnnexAlias.Wrong.different_roots
#print axioms JsProof.Test262.AnnexAlias.Wrong.canonicals

end JsProof.Test262.AnnexAlias.Wrong
