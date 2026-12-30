import Test262RegExpClassCapture
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpClassCapture.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpClassCapture.lexAll s | none
  let c ← RegExpClassCapture.parse ts
  return RegExpClassCapture.check c

theorem multiple : checked r#"var out=/([\0]+)/u.exec("x\u0000\u0000");assert.sameValue(out.length,2);assert.sameValue(out[1],"\u0000\u0000");"# = some true := by kernel_rfl
theorem rebound : checked r#"var x=/([a-z]+)/u.exec("aa");assert.sameValue(x[0],"aa");var x=/([a-z]+)/u.exec("-");assert.sameValue(x,null);"# = some true := by kernel_rfl
theorem astral : checked r#"var out=/([\u{1f600}])/u.exec("\ud83d\ude00");assert.sameValue(out[1],"\ud83d\ude00");"# = some true := by kernel_rfl
theorem negative : checked r#"var x=/([^\0])/u.exec("0");assert.sameValue(x[1],"0");"# = some true := by kernel_rfl

#print axioms JsProof.Test262.RegExpClassCapture.Ordinary.multiple
#print axioms JsProof.Test262.RegExpClassCapture.Ordinary.rebound
#print axioms JsProof.Test262.RegExpClassCapture.Ordinary.astral
#print axioms JsProof.Test262.RegExpClassCapture.Ordinary.negative

end JsProof.Test262.RegExpClassCapture.Ordinary
