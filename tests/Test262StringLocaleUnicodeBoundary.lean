import Test262StringLocaleUnicode
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringLocaleUnicode.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := StringLocaleUnicode.lexAll s | return false
  return (StringLocaleUnicode.parse ts).isSome

theorem excluded_explicit : admitted r#"assert.sameValue("I".toLocaleLowerCase("tr"), "i");"# = false := by kernel_rfl
theorem excluded_generic : admitted r#"assert.sameValue("Y".toLowerCase(), "y");"# = false := by kernel_rfl
theorem excluded_hook : admitted r#"assert.sameValue(x.toLocaleUpperCase(), "B");"# = false := by kernel_rfl
theorem excluded_effect : admitted r#"assert.sameValue("A".toLocaleLowerCase(), "a", reason());"# = false := by kernel_rfl
theorem excluded_trailing : admitted r#"assert.sameValue("A".toLocaleLowerCase(), "a"); fail();"# = false := by kernel_rfl
theorem excluded_open_comment : admitted r#"assert.sameValue("A".toLocaleLowerCase(), "a"); /*
assert.sameValue("B".toLocaleLowerCase(), "b");"# = false := by kernel_rfl

#print axioms JsProof.Test262.StringLocaleUnicode.Boundary.excluded_explicit
#print axioms JsProof.Test262.StringLocaleUnicode.Boundary.excluded_generic
#print axioms JsProof.Test262.StringLocaleUnicode.Boundary.excluded_hook
#print axioms JsProof.Test262.StringLocaleUnicode.Boundary.excluded_effect
#print axioms JsProof.Test262.StringLocaleUnicode.Boundary.excluded_trailing
#print axioms JsProof.Test262.StringLocaleUnicode.Boundary.excluded_open_comment

end JsProof.Test262.StringLocaleUnicode.Boundary
