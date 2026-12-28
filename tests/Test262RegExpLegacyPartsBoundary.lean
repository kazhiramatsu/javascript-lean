import Test262RegExpLegacyParts
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpLegacyParts.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_binder : accepted "var result; h = /\\053/.exec(\"+\"); assert.sameValue(result[0], \"+\");" = false := by kernel_rfl

theorem excluded_name : accepted "var found; found = /a/.exec(\"a\"); var copy; copy = /b/.exec(\"b\"); assert.sameValue(copy[0], \"b\");" = false := by kernel_rfl

theorem excluded_late : accepted "var result; result = /(?=x)+/u.exec(\"x\"); assert.sameValue(result[0],\"\");" = false := by kernel_rfl

theorem excluded_effect : accepted "assert.sameValue(/\\012/.exec(getText())[0],\"\\n\");" = false := by kernel_rfl

end JsProof.Test262.RegExpLegacyParts.Boundary

#print axioms JsProof.Test262.RegExpLegacyParts.Boundary.excluded_binder
#print axioms JsProof.Test262.RegExpLegacyParts.Boundary.excluded_name
#print axioms JsProof.Test262.RegExpLegacyParts.Boundary.excluded_late
#print axioms JsProof.Test262.RegExpLegacyParts.Boundary.excluded_effect
