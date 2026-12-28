import Test262RegExpTextMatch
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpTextMatch.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_holes : accepted "const sample = '𠀀a💕';\nfunction results(r) { return RegExp.prototype[Symbol.match].call(r, sample); }\nassert.compareArray(results(/./gv), [\"𠀀\", , \"💕\"]);" = false := by kernel_rfl

theorem excluded_swap : accepted "const sample = '𠀀a💕';\nfunction results(r) { return RegExp.prototype[Symbol.match].call(sample, r); }\nassert.compareArray(results(/./gv), [\"𠀀\", \"a\", \"💕\"]);" = false := by kernel_rfl

theorem excluded_symbol : accepted "const sample = '𠀀a💕';\nfunction results(r) { return RegExp.prototype[Symbol.matchAll].call(r, sample); }\nassert.compareArray(results(/./gv), [\"𠀀\", \"a\", \"💕\"]);" = false := by kernel_rfl

theorem excluded_reference : accepted "const sample = '𠀀a💕';\nfunction results(r) { return RegExp.prototype[Symbol.match].call(r, sample); }\nassert.compareArray(other(/./gv), [\"𠀀\", \"a\", \"💕\"]);" = false := by kernel_rfl

theorem excluded_same : accepted "const sample = '𠀀a💕';\nfunction results(r) { return RegExp.prototype[Symbol.match].call(r, sample); }\nassert.sameValue(results(/./gv), [\"𠀀\", \"a\", \"💕\"]);" = false := by kernel_rfl

theorem excluded_addition : accepted "const sample = '𠀀a💕';\nfunction results(r) { return RegExp.prototype[Symbol.match].call(r, sample); }\nassert.compareArray(results(/./gv), [\"𠀀\", \"a\" + \"\", \"💕\"]);" = false := by kernel_rfl

theorem excluded_nonliteral : accepted "const sample = '𠀀a💕';\nfunction results(r) { return RegExp.prototype[Symbol.match].call(r, sample); }\nassert.compareArray(results(/./iy), [\"𠀀\", \"a\", \"💕\"]);" = false := by kernel_rfl

theorem excluded_extra : accepted "const sample = '𠀀a💕';\nfunction results(r) { return RegExp.prototype[Symbol.match].call(r, sample); }\nassert.compareArray(results(/./gv), [\"𠀀\", \"a\", \"💕\"]);assert.sameValue(1, 1);" = false := by kernel_rfl

end JsProof.Test262.RegExpTextMatch.Boundary

#print axioms JsProof.Test262.RegExpTextMatch.Boundary.excluded_holes
#print axioms JsProof.Test262.RegExpTextMatch.Boundary.excluded_swap
#print axioms JsProof.Test262.RegExpTextMatch.Boundary.excluded_symbol
#print axioms JsProof.Test262.RegExpTextMatch.Boundary.excluded_reference
#print axioms JsProof.Test262.RegExpTextMatch.Boundary.excluded_same
#print axioms JsProof.Test262.RegExpTextMatch.Boundary.excluded_addition
#print axioms JsProof.Test262.RegExpTextMatch.Boundary.excluded_nonliteral
#print axioms JsProof.Test262.RegExpTextMatch.Boundary.excluded_extra
