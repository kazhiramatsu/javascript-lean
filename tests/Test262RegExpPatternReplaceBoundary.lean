import Test262RegExpPatternReplace
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpPatternReplace.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_regexp : accepted "assert.sameValue(\"a\".replace(fn(),\"\"),\"\");" = false := by kernel_rfl

theorem excluded_template : accepted "assert.sameValue(\"x\".replace(/x/,fn()),\"\");" = false := by kernel_rfl

theorem excluded_partial : accepted "assert.sameValue(\"x\".replaceAll(/x/,\"?\"),\"?\");" = false := by kernel_rfl

theorem excluded_literal : accepted "assert.sameValue(\"x\".replace(/x/gg,\"?\"),\"?\");" = false := by kernel_rfl

theorem excluded_unicode : accepted "assert.sameValue(\"x\".replace(/x/u,\"?\"),\"?\");" = false := by kernel_rfl

theorem excluded_escape : accepted "assert.sameValue(\"x\".replace(/[\\x8]/,\"?\"),\"x\");" = false := by kernel_rfl

theorem excluded_range : accepted "assert.sameValue(\"x\".replace(/[z-a]/,\"?\"),\"x\");" = false := by kernel_rfl

theorem excluded_name : accepted "var x=\"a\".replace(/a/,\"!\");var y=\"!\";assert.sameValue(x,z);" = false := by kernel_rfl

theorem excluded_duplicate : accepted "var x=\"a\".replace(/a/,\"!\");var x=\"!\";assert.sameValue(x,x);" = false := by kernel_rfl

theorem excluded_shadow : accepted "var x=\"a\".replace(/a/,\"!\");var assert=\"!\";assert.sameValue(x,assert);" = false := by kernel_rfl

theorem excluded_suffix : accepted "assert.sameValue(\"x\".replace(/x/,\"?\"),\"?\");go();" = false := by kernel_rfl

theorem excluded_method : accepted "assert.sameValue(\"x\".search(/x/,\"?\"),\"?\");" = false := by kernel_rfl

end JsProof.Test262.RegExpPatternReplace.Boundary

#print axioms JsProof.Test262.RegExpPatternReplace.Boundary.excluded_regexp
#print axioms JsProof.Test262.RegExpPatternReplace.Boundary.excluded_template
#print axioms JsProof.Test262.RegExpPatternReplace.Boundary.excluded_partial
#print axioms JsProof.Test262.RegExpPatternReplace.Boundary.excluded_literal
#print axioms JsProof.Test262.RegExpPatternReplace.Boundary.excluded_unicode
#print axioms JsProof.Test262.RegExpPatternReplace.Boundary.excluded_escape
#print axioms JsProof.Test262.RegExpPatternReplace.Boundary.excluded_range
#print axioms JsProof.Test262.RegExpPatternReplace.Boundary.excluded_name
#print axioms JsProof.Test262.RegExpPatternReplace.Boundary.excluded_duplicate
#print axioms JsProof.Test262.RegExpPatternReplace.Boundary.excluded_shadow
#print axioms JsProof.Test262.RegExpPatternReplace.Boundary.excluded_suffix
#print axioms JsProof.Test262.RegExpPatternReplace.Boundary.excluded_method
