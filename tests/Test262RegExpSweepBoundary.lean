import Test262RegExpSweep
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpSweep.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_flags : accepted "var shortText = \"!\";\nassert.sameValue(/\\w/.exec(shortText), null);\nvar value = \"_7\" + \"Q\";\nvar rx = /\\w/;\nvar total = 0;\nwhile (rx.exec(value) !== null) { total++; }\nassert.sameValue(value.length, total);" = false := by kernel_rfl

theorem excluded_sticky : accepted "var shortText = \"!\";\nassert.sameValue(/\\w/.exec(shortText), null);\nvar value = \"_7\" + \"Q\";\nvar rx = /\\w/gy;\nvar total = 0;\nwhile (rx.exec(value) !== null) { total++; }\nassert.sameValue(value.length, total);" = false := by kernel_rfl

theorem excluded_wrong : accepted "var shortText = \"!\";\nassert.sameValue(/\\w/.exec(shortText), null);\nvar value = \"_7\" + \"Q\";\nvar rx = /\\w/g;\nvar total = 0;\nwhile (rx.exec(shortText) !== null) { total++; }\nassert.sameValue(value.length, total);" = false := by kernel_rfl

theorem excluded_nul : accepted "var shortText = \"!\";\nassert.sameValue(/\\w/.exec(shortText), null);\nvar value = \"_7\" + \"Q\";\nvar rx = /\\w/g;\nvar total = 0;\nwhile (rx.exec(value) != null) { total++; }\nassert.sameValue(value.length, total);" = false := by kernel_rfl

theorem excluded_decl : accepted "var shortText = \"!\";\nassert.sameValue(/\\w/.exec(shortText), null);\nvar value = \"_7\" + \"Q\";\nvar rx = /\\w/g;\nvar total = 1;\nwhile (rx.exec(value) !== null) { total++; }\nassert.sameValue(value.length, total);" = false := by kernel_rfl

theorem excluded_alias : accepted "var value = \"!\";\nassert.sameValue(/\\w/.exec(value), null);\nvar value = \"_7\" + \"Q\";\nvar rx = /\\w/g;\nvar total = 0;\nwhile (rx.exec(value) !== null) { total++; }\nassert.sameValue(value.length, total);" = false := by kernel_rfl

theorem excluded_shadow : accepted "var shortText = \"!\";\nassert.sameValue(/\\w/.exec(shortText), null);\nvar value = \"_7\" + \"Q\";\nvar RegExp = /\\w/g;\nvar total = 0;\nwhile (RegExp.exec(value) !== null) { total++; }\nassert.sameValue(value.length, total);" = false := by kernel_rfl

theorem excluded_index : accepted "var shortText = \"!\";\nassert.sameValue(/\\w/.exec(shortText), null);\nvar value = \"_7\" + \"Q\";\nvar rx = /\\w/g;\nvar total = 0;\nwhile (rx.exec(value) !== null) { value++; }\nassert.sameValue(value.length, total);" = false := by kernel_rfl

theorem excluded_postfix : accepted "var shortText = \"!\";\nassert.sameValue(/\\w/.exec(shortText), null);\nvar value = \"_7\" + \"Q\";\nvar rx = /\\w/g;\nvar total = 0;\nwhile (rx.exec(value) !== null) { total\n++; }\nassert.sameValue(value.length, total);" = false := by kernel_rfl

theorem excluded_false_count : accepted "var shortText = \"!\";\nassert.sameValue(/\\w/.exec(shortText), null);\nvar value = \"_7\" + \"Q\";\nvar rx = /\\w/g;\nvar total = 0;\nwhile (rx.exec(value) !== null) { total++; }\nassert.sameValue(shortText.length, total);" = false := by kernel_rfl

theorem excluded_many : accepted "var shortText = \"!\";\nassert.sameValue(/\\w/.exec(shortText), null);\nvar value = \"_7\" + \"Q\";\nvar rx = /\\w+/g;\nvar total = 0;\nwhile (rx.exec(value) !== null) { total++; }\nassert.sameValue(value.length, total);" = false := by kernel_rfl

theorem excluded_empty_pattern : accepted "var shortText = \"!\";\nassert.sameValue(/\\w/.exec(shortText), null);\nvar value = \"_7\" + \"Q\";\nvar rx = /(?:)/g;\nvar total = 0;\nwhile (rx.exec(value) !== null) { total++; }\nassert.sameValue(value.length, total);" = false := by kernel_rfl

theorem excluded_broken : accepted "var shortText = \"!\";\nassert.sameValue(/\\w/.exec(shortText), null);\nvar value = \"_7\" + \"Q\";\nvar rx = /\\w/g;\nvar total = 0;\nwhile (rx.exec(value) !== null) { total++;\n break; }\nassert.sameValue(value.length, total);" = false := by kernel_rfl

theorem excluded_suffix : accepted "var shortText = \"!\";\nassert.sameValue(/\\w/.exec(shortText), null);\nvar value = \"_7\" + \"Q\";\nvar rx = /\\w/g;\nvar total = 0;\nwhile (rx.exec(value) !== null) { total++; }\nassert.sameValue(value.length, total); value = null;" = false := by kernel_rfl

end JsProof.Test262.RegExpSweep.Boundary

#print axioms JsProof.Test262.RegExpSweep.Boundary.excluded_flags
#print axioms JsProof.Test262.RegExpSweep.Boundary.excluded_sticky
#print axioms JsProof.Test262.RegExpSweep.Boundary.excluded_wrong
#print axioms JsProof.Test262.RegExpSweep.Boundary.excluded_nul
#print axioms JsProof.Test262.RegExpSweep.Boundary.excluded_decl
#print axioms JsProof.Test262.RegExpSweep.Boundary.excluded_alias
#print axioms JsProof.Test262.RegExpSweep.Boundary.excluded_shadow
#print axioms JsProof.Test262.RegExpSweep.Boundary.excluded_index
#print axioms JsProof.Test262.RegExpSweep.Boundary.excluded_postfix
#print axioms JsProof.Test262.RegExpSweep.Boundary.excluded_false_count
#print axioms JsProof.Test262.RegExpSweep.Boundary.excluded_many
#print axioms JsProof.Test262.RegExpSweep.Boundary.excluded_empty_pattern
#print axioms JsProof.Test262.RegExpSweep.Boundary.excluded_broken
#print axioms JsProof.Test262.RegExpSweep.Boundary.excluded_suffix
