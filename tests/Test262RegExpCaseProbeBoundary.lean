import Test262RegExpCaseProbe
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpCaseProbe.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := RegExpCaseProbe.lexAll s | return false
  return (RegExpCaseProbe.parse ts).isSome

theorem excluded_range : admitted r#"assert.sameValue(/[a]/iu.test("a"),true);"# = false := by kernel_rfl
theorem excluded_supplement : admitted r#"assert.sameValue(/\u{10400}/iu.test("\u{10428}"),true);"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"var assert = 1; var memo = ""; assert.sameValue(/(a)/i.test("a"),true);"# = false := by kernel_rfl
theorem excluded_disallowed : admitted r#"assert.sameValue(/\ua7cf/i.test("\ua7ce"),true);"# = false := by kernel_rfl
theorem excluded_keyed : admitted r#"assert.sameValue(/(a)/ui["test"]("a"),true);"# = false := by kernel_rfl
theorem excluded_braced : admitted r#"assert.sameValue(/\u{61}/i.test("a"),true);"# = false := by kernel_rfl

#print axioms JsProof.Test262.RegExpCaseProbe.Boundary.excluded_range
#print axioms JsProof.Test262.RegExpCaseProbe.Boundary.excluded_supplement
#print axioms JsProof.Test262.RegExpCaseProbe.Boundary.excluded_shadow
#print axioms JsProof.Test262.RegExpCaseProbe.Boundary.excluded_disallowed
#print axioms JsProof.Test262.RegExpCaseProbe.Boundary.excluded_keyed
#print axioms JsProof.Test262.RegExpCaseProbe.Boundary.excluded_braced

end JsProof.Test262.RegExpCaseProbe.Boundary
