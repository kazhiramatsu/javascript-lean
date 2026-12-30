import Test262RegExpFoldIntervals
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpFoldIntervals.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpFoldIntervals.lexAll s | none
  let c ← RegExpFoldIntervals.parse ts
  return RegExpFoldIntervals.check c

theorem short : checked r#"assert.compareArray(/[A-C]+/ui.exec("1bAd"),["b"]);"# = some false := by kernel_rfl
theorem missing : checked r#"assert.sameValue(/[\u017e-\u0180]+/iu.exec("S"),null);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.RegExpFoldIntervals.Wrong.short
#print axioms JsProof.Test262.RegExpFoldIntervals.Wrong.missing

end JsProof.Test262.RegExpFoldIntervals.Wrong
