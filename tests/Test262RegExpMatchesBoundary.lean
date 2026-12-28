import Test262RegExpMatches
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpMatches.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_other : accepted "assert.sameValue(/a/g[Symbol.search]('d'),null);" = false := by kernel_rfl

theorem excluded_suffix : accepted "assert.sameValue(/a/[Symbol.match]('z'),null);0;" = false := by kernel_rfl

theorem excluded_shadow : accepted "var Symbol={};assert.sameValue(/x/g[Symbol.match](''),null);" = false := by kernel_rfl

theorem excluded_second : accepted "assert.sameValue(/a/[Symbol.match]('x','y'),null);" = false := by kernel_rfl

theorem excluded_duplicate : accepted "assert.sameValue(/x/gg[Symbol.match]('z'),null);" = false := by kernel_rfl

theorem excluded_unicode : accepted "assert.sameValue(/x/u[Symbol.match]('z'),null);" = false := by kernel_rfl

end JsProof.Test262.RegExpMatches.Boundary

#print axioms JsProof.Test262.RegExpMatches.Boundary.excluded_other
#print axioms JsProof.Test262.RegExpMatches.Boundary.excluded_suffix
#print axioms JsProof.Test262.RegExpMatches.Boundary.excluded_shadow
#print axioms JsProof.Test262.RegExpMatches.Boundary.excluded_second
#print axioms JsProof.Test262.RegExpMatches.Boundary.excluded_duplicate
#print axioms JsProof.Test262.RegExpMatches.Boundary.excluded_unicode
