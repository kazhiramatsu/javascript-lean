import Test262RegExpUGrammar
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpUGrammar.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := RegExpUGrammar.lexAll s | return false
  return (RegExpUGrammar.parse ts).isSome

theorem excluded_identity : admitted r#"assert.throws(SyntaxError, () => eval(`/\\g/u`));"# = false := by kernel_rfl
theorem excluded_extra : admitted r#"assert.throws(SyntaxError, () => eval(`/\\x!/u;1`));"# = false := by kernel_rfl
theorem excluded_dynamic : admitted r#"assert.throws(SyntaxError, () => eval(`/${s}/u`));"# = false := by kernel_rfl
theorem excluded_legacy : admitted r#"assert.throws(SyntaxError, () => eval(`/\\Q/`));"# = false := by kernel_rfl
theorem excluded_octal : admitted r#"assert.compareArray(/\052/u.exec("x"), ["x"]);"# = false := by kernel_rfl
theorem excluded_outside : admitted r#"assert.throws(SyntaxError, () => eval(`/[\\c7]/u`)); void 0;"# = false := by kernel_rfl
theorem excluded_constructor : admitted r#"assert.throws(SyntaxError, () => Function(`/\\A/u`));"# = false := by kernel_rfl
theorem excluded_assertion : admitted r#"assert.compareArray(/k(?=p)+/u.exec("kp"), ["k"]);"# = false := by kernel_rfl
theorem excluded_hex : admitted r#"assert.sameValue(/[\xZ2]/u.exec("z"), null);"# = false := by kernel_rfl

#print axioms JsProof.Test262.RegExpUGrammar.Boundary.excluded_identity
#print axioms JsProof.Test262.RegExpUGrammar.Boundary.excluded_extra
#print axioms JsProof.Test262.RegExpUGrammar.Boundary.excluded_dynamic
#print axioms JsProof.Test262.RegExpUGrammar.Boundary.excluded_legacy
#print axioms JsProof.Test262.RegExpUGrammar.Boundary.excluded_octal
#print axioms JsProof.Test262.RegExpUGrammar.Boundary.excluded_outside
#print axioms JsProof.Test262.RegExpUGrammar.Boundary.excluded_constructor
#print axioms JsProof.Test262.RegExpUGrammar.Boundary.excluded_assertion
#print axioms JsProof.Test262.RegExpUGrammar.Boundary.excluded_hex

end JsProof.Test262.RegExpUGrammar.Boundary
