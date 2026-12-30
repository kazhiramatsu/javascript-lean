import Test262AnnexDynamicComment
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.AnnexDynamicComment.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := AnnexDynamicComment.lexAll s | none
  let c ← AnnexDynamicComment.parse ts
  return AnnexDynamicComment.check c

theorem bad_body : checked r#"assert.throws(SyntaxError, () => Function("--> body"));"# = some false := by kernel_rfl
theorem after_break : checked r#"assert.throws(SyntaxError, () => Function("\r--> comment", "  "));"# = some false := by kernel_rfl
theorem opening : checked r#"assert.throws(SyntaxError, () => Function("<!-- header", "<!-- body"));"# = some false := by kernel_rfl

#print axioms JsProof.Test262.AnnexDynamicComment.Wrong.bad_body
#print axioms JsProof.Test262.AnnexDynamicComment.Wrong.after_break
#print axioms JsProof.Test262.AnnexDynamicComment.Wrong.opening

end JsProof.Test262.AnnexDynamicComment.Wrong
