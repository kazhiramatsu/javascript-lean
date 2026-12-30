import Test262RegExpBraced
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpBraced.Boundary

private def admitted (s : String) : Bool := (line s).isSome

theorem excluded_dynamic : admitted r#"assert.sameValue(eval(other).exec('a'), null);"# = false := by kernel_rfl
theorem excluded_template : admitted r#"assert.throws(SyntaxError, () => eval(`/\\u{${x}}/u`));"# = false := by kernel_rfl
theorem excluded_modified : admitted r#"assert.sameValue(eval(`/\\u{${"0".repeat(Math.pow(2, 23)) + "1234"}}/u`).exec('a'), null);"# = false := by kernel_rfl
theorem excluded_flag : admitted r#"assert.sameValue(/\u{41}/ig.exec('a'), null);"# = false := by kernel_rfl
theorem excluded_low : admitted r#"assert.sameValue(/\u{1}/u.exec('u'.repeat(-2)), null);"# = false := by kernel_rfl
theorem excluded_big : admitted r#"assert.sameValue(/\u{1}/u.exec('u'.repeat(80)), null);"# = false := by kernel_rfl
theorem excluded_order : admitted r#"assert.compareArray(/\u{1}/u.exec('u'), null);"# = false := by kernel_rfl
theorem excluded_mismatch : admitted r#"assert.sameValue(/\u{1}/u.exec('u'), ['a']);"# = false := by kernel_rfl
theorem excluded_extra : admitted r#"assert.sameValue(/\u{1}/u.exec('u'), null); go();"# = false := by kernel_rfl
theorem excluded_unmatch : admitted r#"assert.throws(SyntaxError, () => eval(`/[\\u{3}/u`));"# = false := by kernel_rfl
theorem excluded_computed : admitted r#"assert.sameValue(/\u{1}/u['exec']('u'), null);"# = false := by kernel_rfl
theorem excluded_subject : admitted r#"assert.sameValue(/\u{1}/u.exec(s), null);"# = false := by kernel_rfl

#print axioms JsProof.Test262.RegExpBraced.Boundary.excluded_dynamic
#print axioms JsProof.Test262.RegExpBraced.Boundary.excluded_template
#print axioms JsProof.Test262.RegExpBraced.Boundary.excluded_modified
#print axioms JsProof.Test262.RegExpBraced.Boundary.excluded_flag
#print axioms JsProof.Test262.RegExpBraced.Boundary.excluded_low
#print axioms JsProof.Test262.RegExpBraced.Boundary.excluded_big
#print axioms JsProof.Test262.RegExpBraced.Boundary.excluded_order
#print axioms JsProof.Test262.RegExpBraced.Boundary.excluded_mismatch
#print axioms JsProof.Test262.RegExpBraced.Boundary.excluded_extra
#print axioms JsProof.Test262.RegExpBraced.Boundary.excluded_unmatch
#print axioms JsProof.Test262.RegExpBraced.Boundary.excluded_computed
#print axioms JsProof.Test262.RegExpBraced.Boundary.excluded_subject

end JsProof.Test262.RegExpBraced.Boundary
