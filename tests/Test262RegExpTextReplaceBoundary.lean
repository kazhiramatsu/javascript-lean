import Test262RegExpTextReplace
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpTextReplace.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_free : accepted "const sample = '𠀀a❤';\nfunction rewrite(rx, sub) { return RegExp.prototype[Symbol.replace].call(rx, sample, sub); }\nassert.sameValue(rewrite(/./gv, (piece, pos) => `<${piece}=${index}>`), \"\");" = false := by kernel_rfl

theorem excluded_duplicate : accepted "const sample = '𠀀a❤';\nfunction rewrite(rx, sub) { return RegExp.prototype[Symbol.replace].call(rx, sample, sub); }\nassert.sameValue(rewrite(/./gv, (piece, piece) => `<${piece}=${pos}>`), \"\");" = false := by kernel_rfl

theorem excluded_line : accepted "const sample = '𠀀a❤';\nfunction rewrite(rx, sub) { return RegExp.prototype[Symbol.replace].call(rx, sample, sub); }\nassert.sameValue(rewrite(/./gv, (piece, pos) \n=> `<${piece}=${pos}>`), \"\");" = false := by kernel_rfl

theorem excluded_closure : accepted "const sample = '𠀀a❤';\nfunction rewrite(rx, sub) { return RegExp.prototype[Symbol.replace].call(rx, sample, sub); }\nassert.sameValue(rewrite(/./gv, (piece, pos) => `<${sample}=${pos}>`), \"\");" = false := by kernel_rfl

theorem excluded_extra : accepted "const sample = '𠀀a❤';\nfunction rewrite(rx, sub) { return RegExp.prototype[Symbol.replace].call(rx, sample, sub, sub); }\nassert.sameValue(rewrite(/./gv, (piece, pos) => `<${piece}=${pos}>`), \"\");" = false := by kernel_rfl

theorem excluded_mismatch : accepted "const sample = '𠀀a❤';\nfunction rewrite(rx, sub) { return RegExp.prototype[Symbol.replace].call(rx, sample, other); }\nassert.sameValue(rewrite(/./gv, (piece, pos) => `<${piece}=${pos}>`), \"\");" = false := by kernel_rfl

theorem excluded_order : accepted "const sample = '𠀀a❤';\nfunction rewrite(rx, sub) { return RegExp.prototype[Symbol.replace].call(rx, sub, sample); }\nassert.sameValue(rewrite(/./gv, (piece, pos) => `<${piece}=${pos}>`), \"\");" = false := by kernel_rfl

theorem excluded_expression : accepted "const sample = '𠀀a❤';\nfunction rewrite(rx, sub) { return RegExp.prototype[Symbol.replace].call(rx, sample, sub); }\nassert.sameValue(rewrite(/./gv, (piece, pos) => `<${piece}=${pos + 1}>`), \"\");" = false := by kernel_rfl

theorem excluded_escape : accepted "const sample = '𠀀a❤';\nfunction rewrite(rx, sub) { return RegExp.prototype[Symbol.replace].call(rx, sample, sub); }\nassert.sameValue(rewrite(/./gv, (piece, pos) => `\\n${piece}=${pos}>`), \"\");" = false := by kernel_rfl

theorem excluded_directive : accepted "const sample = '𠀀a❤';\nfunction rewrite(rx, sub) { 'use strict'; return RegExp.prototype[Symbol.replace].call(rx, sample, sub); }\nassert.sameValue(rewrite(/./gv, (piece, pos) => `<${piece}=${pos}>`), \"\");" = false := by kernel_rfl

end JsProof.Test262.RegExpTextReplace.Boundary

#print axioms JsProof.Test262.RegExpTextReplace.Boundary.excluded_free
#print axioms JsProof.Test262.RegExpTextReplace.Boundary.excluded_duplicate
#print axioms JsProof.Test262.RegExpTextReplace.Boundary.excluded_line
#print axioms JsProof.Test262.RegExpTextReplace.Boundary.excluded_closure
#print axioms JsProof.Test262.RegExpTextReplace.Boundary.excluded_extra
#print axioms JsProof.Test262.RegExpTextReplace.Boundary.excluded_mismatch
#print axioms JsProof.Test262.RegExpTextReplace.Boundary.excluded_order
#print axioms JsProof.Test262.RegExpTextReplace.Boundary.excluded_expression
#print axioms JsProof.Test262.RegExpTextReplace.Boundary.excluded_escape
#print axioms JsProof.Test262.RegExpTextReplace.Boundary.excluded_directive
