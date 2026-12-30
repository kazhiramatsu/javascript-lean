import Test262RegExpUnicodeRows
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpUnicodeRows.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpUnicodeRows.lexAll s | none
  let c ← RegExpUnicodeRows.parse ts
  return RegExpUnicodeRows.check c

theorem twice : checked r#"assert.sameValue(/[]/u.exec("B"), null); assert.compareArray(/[^]/u.exec("\uD83D\uDE05A"),["\u{1F605}"]);"# = some true := by kernel_rfl
theorem grouped : checked r#"function go(x){assert.compareArray(x.exec("Z4"),["Z"]); assert.compareArray(x.exec("\uD800\uDC00"),["\u{10000}"]);} go(/\D/u); go(/[\S]/u);"# = some true := by kernel_rfl
theorem skip : checked r#"assert.compareArray(/[^\uDBFF]/u.exec("\uDBFFB"),["B"]);"# = some true := by kernel_rfl
theorem take : checked r#"assert.compareArray(/.*x/u.exec("s\uD800\uDC38xx"),["s\uD800\uDC38xx"]);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.RegExpUnicodeRows.Ordinary.twice
#print axioms JsProof.Test262.RegExpUnicodeRows.Ordinary.grouped
#print axioms JsProof.Test262.RegExpUnicodeRows.Ordinary.skip
#print axioms JsProof.Test262.RegExpUnicodeRows.Ordinary.take

end JsProof.Test262.RegExpUnicodeRows.Ordinary
