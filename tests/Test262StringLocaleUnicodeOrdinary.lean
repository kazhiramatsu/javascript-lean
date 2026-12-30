import Test262StringLocaleUnicode
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringLocaleUnicode.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := StringLocaleUnicode.lexAll s | none
  let c ← StringLocaleUnicode.parse ts
  return StringLocaleUnicode.check c

theorem context : checked r#"assert.sameValue("D\u180E\u03A3".toLocaleLowerCase(), "d\u180E\u03C2");"# = some true := by kernel_rfl
theorem skip : checked r#"assert.sameValue("G\u03A3\u0345G".toLocaleLowerCase(), "g\u03C3\u0345g");"# = some true := by kernel_rfl
theorem ligature : checked r#"assert.sameValue("b\uFB04".toLocaleUpperCase(), "BFFL", "ligature");"# = some true := by kernel_rfl
theorem pair : checked r#"assert.sameValue("\uD801\uDC01\uDC00".toLocaleLowerCase(), "\uD801\uDC29\uDC00");"# = some true := by kernel_rfl

#print axioms JsProof.Test262.StringLocaleUnicode.Ordinary.context
#print axioms JsProof.Test262.StringLocaleUnicode.Ordinary.skip
#print axioms JsProof.Test262.StringLocaleUnicode.Ordinary.ligature
#print axioms JsProof.Test262.StringLocaleUnicode.Ordinary.pair

end JsProof.Test262.StringLocaleUnicode.Ordinary
