import Test262RegExpCompileTraits
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpCompileTraits.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_shadow : accepted "var RegExp; verifyProperty(RegExp.prototype, 'compile', { writable: true, configurable: true, enumerable: false });" = false := by kernel_rfl

theorem excluded_repeat : accepted "verifyProperty(RegExp.prototype, 'compile', { writable: true, configurable: true, enumerable: false });verifyProperty(RegExp.prototype, 'compile', { writable: true, configurable: true, enumerable: false });" = false := by kernel_rfl

theorem excluded_duplicate : accepted "verifyProperty(RegExp.prototype, \"compile\", { writable: true, enumerable: false, writable: false, configurable: true });" = false := by kernel_rfl

theorem excluded_dynamic : accepted "verifyProperty(RegExp.prototype, \"compile\", { enumerable: false, writable: foo(), configurable: true });" = false := by kernel_rfl

end JsProof.Test262.RegExpCompileTraits.Boundary

#print axioms JsProof.Test262.RegExpCompileTraits.Boundary.excluded_shadow
#print axioms JsProof.Test262.RegExpCompileTraits.Boundary.excluded_repeat
#print axioms JsProof.Test262.RegExpCompileTraits.Boundary.excluded_duplicate
#print axioms JsProof.Test262.RegExpCompileTraits.Boundary.excluded_dynamic
