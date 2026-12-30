import Test262RegExpUnicodeRows
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpUnicodeRows.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := RegExpUnicodeRows.lexAll s | return false
  return (RegExpUnicodeRows.parse ts).isSome

theorem excluded_wrong_flag : admitted r#"assert.compareArray(/./.exec("B"), ["B"]);"# = false := by kernel_rfl
theorem excluded_raw_property : admitted r#"assert.compareArray(/./u.jsx("C"),["C"]);"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"function go(assert){assert.sameValue(assert.exec(""),null);}go(/./u);"# = false := by kernel_rfl
theorem excluded_missing : admitted r#"function f(r){assert.sameValue(r.exec(""),null);}"# = false := by kernel_rfl
theorem excluded_crossed : admitted r#"function go(rx){assert.sameValue(ry.exec(""),null);}go(/./u);"# = false := by kernel_rfl
theorem excluded_capture : admitted r#"assert.compareArray(/(u)/u.exec("u"),["u"]);"# = false := by kernel_rfl
theorem excluded_trailing : admitted r#"assert.compareArray(/v/u.exec("v"),["v"]); doNothing();"# = false := by kernel_rfl

#print axioms JsProof.Test262.RegExpUnicodeRows.Boundary.excluded_wrong_flag
#print axioms JsProof.Test262.RegExpUnicodeRows.Boundary.excluded_raw_property
#print axioms JsProof.Test262.RegExpUnicodeRows.Boundary.excluded_shadow
#print axioms JsProof.Test262.RegExpUnicodeRows.Boundary.excluded_missing
#print axioms JsProof.Test262.RegExpUnicodeRows.Boundary.excluded_crossed
#print axioms JsProof.Test262.RegExpUnicodeRows.Boundary.excluded_capture
#print axioms JsProof.Test262.RegExpUnicodeRows.Boundary.excluded_trailing

end JsProof.Test262.RegExpUnicodeRows.Boundary
