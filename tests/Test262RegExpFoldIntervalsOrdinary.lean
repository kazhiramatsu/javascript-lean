import Test262RegExpFoldIntervals
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpFoldIntervals.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpFoldIntervals.lexAll s | none
  let c ← RegExpFoldIntervals.parse ts
  return RegExpFoldIntervals.check c

theorem interior : checked r#"assert.compareArray(/[\u017e-\u0180]+/iu.exec("1sS?"),["sS"]);"# = some true := by kernel_rfl
theorem planes : checked r#"assert.compareArray(/[\u{10402}-\u{10404}\u{10430}-\u{10432}]+/ui.exec("\u{10401}\u{1042a}\u{10403}\u{1042c}\u{10408}\u{10431}\u{1040a}\u{10433}"),["\u{1042a}\u{10403}\u{1042c}\u{10408}\u{10431}\u{1040a}"]);"# = some true := by kernel_rfl
theorem inverted : checked r#"assert.compareArray(/[^A-Dx]+/iu.exec("ax9!C"),["9!"]); assert.sameValue(/[^A-K]+/ui.exec("\u212a"),null);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.RegExpFoldIntervals.Ordinary.interior
#print axioms JsProof.Test262.RegExpFoldIntervals.Ordinary.planes
#print axioms JsProof.Test262.RegExpFoldIntervals.Ordinary.inverted

end JsProof.Test262.RegExpFoldIntervals.Ordinary
