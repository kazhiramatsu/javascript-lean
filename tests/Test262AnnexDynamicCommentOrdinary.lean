import Test262AnnexDynamicComment
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.AnnexDynamicComment.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := AnnexDynamicComment.lexAll s | none
  let c ← AnnexDynamicComment.parse ts
  return AnnexDynamicComment.check c

theorem block_body : checked r#"Function("--> closing");"# = some true := by kernel_rfl
theorem separate : checked r#"Function("\r\n \t--> P", " \t<!-- ignored");"# = some true := by kernel_rfl
theorem both_open : checked r#"Function("<!-- p", "<!-- b");"# = some true := by kernel_rfl
theorem prelude : checked r#"Function("\u2028--> header", "\u2029--> body");"# = some true := by kernel_rfl
theorem bad_params : checked r#"assert.throws(SyntaxError, () => Function("  --> comment", "<!-- body"));"# = some true := by kernel_rfl

#print axioms JsProof.Test262.AnnexDynamicComment.Ordinary.block_body
#print axioms JsProof.Test262.AnnexDynamicComment.Ordinary.separate
#print axioms JsProof.Test262.AnnexDynamicComment.Ordinary.both_open
#print axioms JsProof.Test262.AnnexDynamicComment.Ordinary.prelude
#print axioms JsProof.Test262.AnnexDynamicComment.Ordinary.bad_params

end JsProof.Test262.AnnexDynamicComment.Ordinary
