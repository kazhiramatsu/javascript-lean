import Test262RegExpClassCapture
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpClassCapture.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := RegExpClassCapture.lexAll s | return false
  return (RegExpClassCapture.parse ts).isSome

theorem excluded_decimal : admitted r#"var out=/([\07]+)/u.exec("x\u0000\u0000");assert.sameValue(out.length,2);assert.sameValue(out[1],"\u0000\u0000");"# = false := by kernel_rfl
theorem excluded_legacy : admitted r#"var out=/([\0]+)/.exec("x\u0000\u0000");assert.sameValue(out.length,2);assert.sameValue(out[1],"\u0000\u0000");"# = false := by kernel_rfl
theorem excluded_bad_group : admitted r#"var out=/([\0 ]+/u.exec("x\u0000\u0000");assert.sameValue(out.length,2);assert.sameValue(out[1],"\u0000\u0000");"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"var assert=/([\0]+)/u.exec("x\u0000\u0000");assert.sameValue(assert.length,2);assert.sameValue(assert[1],"\u0000\u0000");"# = false := by kernel_rfl
theorem excluded_wrong_var : admitted r#"var out=/([\0]+)/u.exec("x\u0000\u0000");assert.sameValue(next.length,2);assert.sameValue(out[1],"\u0000\u0000");"# = false := by kernel_rfl
theorem excluded_index : admitted r#"var out=/([\0]+)/u.exec("x\u0000\u0000");assert.sameValue(out.length,2);assert.sameValue(out[4294967295],"\u0000\u0000");"# = false := by kernel_rfl
theorem excluded_ignored : admitted r#"var out=/([\0]+)/u.exec("x\u0000\u0000");assert.sameValue(out.length,2);assert.sameValue(out[1],"\u0000\u0000");void 0;"# = false := by kernel_rfl

#print axioms JsProof.Test262.RegExpClassCapture.Boundary.excluded_decimal
#print axioms JsProof.Test262.RegExpClassCapture.Boundary.excluded_legacy
#print axioms JsProof.Test262.RegExpClassCapture.Boundary.excluded_bad_group
#print axioms JsProof.Test262.RegExpClassCapture.Boundary.excluded_shadow
#print axioms JsProof.Test262.RegExpClassCapture.Boundary.excluded_wrong_var
#print axioms JsProof.Test262.RegExpClassCapture.Boundary.excluded_index
#print axioms JsProof.Test262.RegExpClassCapture.Boundary.excluded_ignored

end JsProof.Test262.RegExpClassCapture.Boundary
