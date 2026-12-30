import Test262RegExpFoldClassCertified
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpFoldClass.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpFoldClass.lexAll s | none
  let c ← RegExpFoldClass.parse ts
  return RegExpFoldClass.check c

theorem lost_case : checked r#"assert.sameValue(/\u0178/iu.exec("!\xff"),null);"# = some false := by kernel_rfl
theorem folded_output : checked r#"assert.compareArray(/\u212a/iu.exec("K"),["k"]);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.RegExpFoldClass.Wrong.lost_case
#print axioms JsProof.Test262.RegExpFoldClass.Wrong.folded_output

end JsProof.Test262.RegExpFoldClass.Wrong
