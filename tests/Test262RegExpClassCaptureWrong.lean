import Test262RegExpClassCapture
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpClassCapture.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpClassCapture.lexAll s | none
  let c ← RegExpClassCapture.parse ts
  return RegExpClassCapture.check c

theorem stale : checked r#"var x=/([a-z])/u.exec("1");assert.sameValue(x,null);var x=/([a-z])/u.exec("z");assert.sameValue(x,null);"# = some false := by kernel_rfl
theorem ascii_digit : checked r#"var out=/([\0])/u.exec("\u0000");assert.sameValue(out[1],"0");"# = some false := by kernel_rfl
theorem count : checked r#"var y=/([ab]*)/u.exec("bbb");assert.sameValue(y.length,1);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.RegExpClassCapture.Wrong.stale
#print axioms JsProof.Test262.RegExpClassCapture.Wrong.ascii_digit
#print axioms JsProof.Test262.RegExpClassCapture.Wrong.count

end JsProof.Test262.RegExpClassCapture.Wrong
