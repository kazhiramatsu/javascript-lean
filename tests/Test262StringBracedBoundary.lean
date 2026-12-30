import Test262StringBraced
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringBraced.Boundary

private def admitted (s : String) : Bool := (line s).isSome

theorem excluded_trailing : admitted r#"assert.sameValue('\u{32}', '2'); run();"# = false := by kernel_rfl
theorem excluded_injection : admitted r#"assert.throws(SyntaxError, () => eval(`"\\u{${x}}"`));"# = false := by kernel_rfl
theorem excluded_fallback : admitted r#"assert.sameValue(eval(`"\\u{${"0".repeat(Math.pow(2, 23)) + "C0DE"}}"`), 'y');"# = false := by kernel_rfl
theorem excluded_power : admitted r#"assert.sameValue(eval(`"\\u{${"0".repeat(f()) + "C0DE"}}"`), 'y');"# = false := by kernel_rfl
theorem excluded_eval_call : admitted r#"assert.sameValue(eval(x), 'Z');"# = false := by kernel_rfl
theorem excluded_direct : admitted r#"assert.throws(SyntaxError, () => eval('other'));"# = false := by kernel_rfl
theorem excluded_headed : admitted r#"assert.sameValue(`${x}\u{90}`, 'Z');"# = false := by kernel_rfl
theorem excluded_overflow : admitted r#"assert.sameValue('\u{1100FF}', 'A');"# = false := by kernel_rfl
theorem excluded_chunk : admitted r#"assert.sameValue('\u{1 0}', 'A');"# = false := by kernel_rfl
theorem excluded_not_hex : admitted r#"assert.sameValue('a', String.fromCodePoint(20));"# = false := by kernel_rfl
theorem excluded_template : admitted r#"assert.sameValue(`\u{ff}${callback()}`, 'B');"# = false := by kernel_rfl
theorem excluded_hidden : admitted r#"assert.throws(SyntaxError, () => eval(`"\\u{99}x"`));"# = false := by kernel_rfl

#print axioms JsProof.Test262.StringBraced.Boundary.excluded_trailing
#print axioms JsProof.Test262.StringBraced.Boundary.excluded_injection
#print axioms JsProof.Test262.StringBraced.Boundary.excluded_fallback
#print axioms JsProof.Test262.StringBraced.Boundary.excluded_power
#print axioms JsProof.Test262.StringBraced.Boundary.excluded_eval_call
#print axioms JsProof.Test262.StringBraced.Boundary.excluded_direct
#print axioms JsProof.Test262.StringBraced.Boundary.excluded_headed
#print axioms JsProof.Test262.StringBraced.Boundary.excluded_overflow
#print axioms JsProof.Test262.StringBraced.Boundary.excluded_chunk
#print axioms JsProof.Test262.StringBraced.Boundary.excluded_not_hex
#print axioms JsProof.Test262.StringBraced.Boundary.excluded_template
#print axioms JsProof.Test262.StringBraced.Boundary.excluded_hidden

end JsProof.Test262.StringBraced.Boundary
