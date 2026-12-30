import Test262StringLocaleUnicode
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringLocaleUnicode.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := StringLocaleUnicode.lexAll s | none
  let c ← StringLocaleUnicode.parse ts
  return StringLocaleUnicode.check c

theorem short : checked r#"assert.sameValue("\u0130".toLocaleLowerCase(), "i");"# = some false := by kernel_rfl
theorem ordinary : checked r#"assert.sameValue("C\u03A3".toLocaleLowerCase(), "c\u03C3");"# = some false := by kernel_rfl
theorem stale : checked r#"assert.sameValue("\uD801\uDC28".toLocaleUpperCase(), "\uD801\uDC28");"# = some false := by kernel_rfl
theorem after : checked r#"assert.sameValue("C".toLocaleLowerCase(), "c"); assert.sameValue("A".toLocaleUpperCase(), "a");"# = some false := by kernel_rfl

#print axioms JsProof.Test262.StringLocaleUnicode.Wrong.short
#print axioms JsProof.Test262.StringLocaleUnicode.Wrong.ordinary
#print axioms JsProof.Test262.StringLocaleUnicode.Wrong.stale
#print axioms JsProof.Test262.StringLocaleUnicode.Wrong.after

end JsProof.Test262.StringLocaleUnicode.Wrong
