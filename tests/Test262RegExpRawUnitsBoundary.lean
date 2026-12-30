import Test262RegExpRawUnits
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpRawUnits.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := RegExpRawUnits.lexAll s | return false
  return (RegExpRawUnits.parse ts).isSome

theorem excluded_legacy_brace : admitted r#"assert.compareArray(eval(`/\\u{41}/`).exec("A"), ["A"]);"# = false := by kernel_rfl
theorem excluded_flag : admitted r#"assert.compareArray(eval(`/b/iu`).exec("b"), ["b"]);"# = false := by kernel_rfl
theorem excluded_suffix : admitted r#"assert.compareArray(eval(`/a/u;0`).exec("a"), ["a"]);"# = false := by kernel_rfl
theorem excluded_leading_space : admitted r#"assert.compareArray(eval(` /a/u`).exec("a"), ["a"]);"# = false := by kernel_rfl
theorem excluded_line : admitted r#"assert.compareArray(eval(`/a\nb/u`).exec("a"), ["a"]);"# = false := by kernel_rfl
theorem excluded_unknown : admitted r#"assert.compareArray(EVAL(`/a/u`).exec("a"), ["a"]);"# = false := by kernel_rfl
theorem excluded_trailing : admitted r#"assert.compareArray(eval(`/a/u`).exec("a"), ["a"]); void 0;"# = false := by kernel_rfl
theorem excluded_hole : admitted r#"assert.compareArray(eval(`/${s}/u`).exec("a"), ["a"]);"# = false := by kernel_rfl
theorem excluded_cutoff : admitted r#"assert.sameValue(eval(`/\\u0/u`).exec("z"), null);"# = false := by kernel_rfl

#print axioms JsProof.Test262.RegExpRawUnits.Boundary.excluded_legacy_brace
#print axioms JsProof.Test262.RegExpRawUnits.Boundary.excluded_flag
#print axioms JsProof.Test262.RegExpRawUnits.Boundary.excluded_suffix
#print axioms JsProof.Test262.RegExpRawUnits.Boundary.excluded_leading_space
#print axioms JsProof.Test262.RegExpRawUnits.Boundary.excluded_line
#print axioms JsProof.Test262.RegExpRawUnits.Boundary.excluded_unknown
#print axioms JsProof.Test262.RegExpRawUnits.Boundary.excluded_trailing
#print axioms JsProof.Test262.RegExpRawUnits.Boundary.excluded_hole
#print axioms JsProof.Test262.RegExpRawUnits.Boundary.excluded_cutoff

end JsProof.Test262.RegExpRawUnits.Boundary
