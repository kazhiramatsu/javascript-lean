import Test262RegExpFoldClassCertified
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpFoldClass.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpFoldClass.lexAll s | none
  let c ← RegExpFoldClass.parse ts
  return RegExpFoldClass.check c

theorem sigma : checked r#"assert.compareArray(/\u03A3/iu.exec("@\u03C2x"),["\u03C2"]); assert.compareArray(/[\u03C2]/ui.exec("\u03C3"),["\u03C3"]);"# = some true := by kernel_rfl
theorem supplement : checked r#"assert.compareArray(/\u{10400}/iu.exec("\ud801\udc28"),["\u{10428}"]);"# = some true := by kernel_rfl
theorem double_negation : checked r#"assert.compareArray(/[^\W]/iu.exec("!\u212a"),["\u212a"]); assert.sameValue(/[^\w]/ui.exec("\u017f"),null);"# = some true := by kernel_rfl
theorem not_full : checked r#"assert.sameValue(/\u00df/iu.exec("ss"),null); assert.compareArray(/[^\u1e9e]/iu.exec("\u00dfq"),["q"]);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.RegExpFoldClass.Ordinary.sigma
#print axioms JsProof.Test262.RegExpFoldClass.Ordinary.supplement
#print axioms JsProof.Test262.RegExpFoldClass.Ordinary.double_negation
#print axioms JsProof.Test262.RegExpFoldClass.Ordinary.not_full

end JsProof.Test262.RegExpFoldClass.Ordinary
