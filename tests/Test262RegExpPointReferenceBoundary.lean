import Test262RegExpPointReference
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpPointReference.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := RegExpPointReference.lexAll s | return false
  return (RegExpPointReference.parse ts).isSome

theorem excluded_missing : admitted r#"assert.sameValue(/(.+)\2/u.exec("xx"), null);"# = false := by kernel_rfl
theorem excluded_octal : admitted r#"assert.sameValue(/\01/u.exec("A"), null);"# = false := by kernel_rfl
theorem excluded_bad_number : admitted r#"assert.sameValue(/(.)\123/u.exec("x"), null);"# = false := by kernel_rfl
theorem excluded_legacy : admitted r#"assert.compareArray(/x(.+)y\1/.exec("x"), ["x"]);"# = false := by kernel_rfl
theorem excluded_scope : admitted r#"assert.compareArray(/((.))\2/u.exec("AA"), ["AA", "A"]);"# = false := by kernel_rfl
theorem excluded_lookahead_quantifier : admitted r#"assert.compareArray(/a(?=b)+/u.exec("ab"), ["a"]);"# = false := by kernel_rfl
theorem excluded_suffix : admitted r#"assert.sameValue(/x(.+)y\1/u.exec("x"), null); FAIL;"# = false := by kernel_rfl
theorem excluded_flag : admitted r#"assert.sameValue(/x(.+)y\1/iu.exec("x"), null);"# = false := by kernel_rfl

#print axioms JsProof.Test262.RegExpPointReference.Boundary.excluded_missing
#print axioms JsProof.Test262.RegExpPointReference.Boundary.excluded_octal
#print axioms JsProof.Test262.RegExpPointReference.Boundary.excluded_bad_number
#print axioms JsProof.Test262.RegExpPointReference.Boundary.excluded_legacy
#print axioms JsProof.Test262.RegExpPointReference.Boundary.excluded_scope
#print axioms JsProof.Test262.RegExpPointReference.Boundary.excluded_lookahead_quantifier
#print axioms JsProof.Test262.RegExpPointReference.Boundary.excluded_suffix
#print axioms JsProof.Test262.RegExpPointReference.Boundary.excluded_flag

end JsProof.Test262.RegExpPointReference.Boundary
