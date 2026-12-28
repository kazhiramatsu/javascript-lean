import Test262RegExpFunction
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpFunction.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse source ts).isSome
  | .error _ => false

theorem excluded_tail : accepted "var label; var cue = /z/;\nassert.sameValue(cue.exec(label), null, \"probe\");\nfunction label(){}\nlabel();" = false := by kernel_rfl

theorem excluded_initialized : accepted "var label = 9; var cue = /z/;\nassert.sameValue(cue.exec(label), null, \"probe\");\nfunction label(){}" = false := by kernel_rfl

theorem excluded_binding : accepted "var label; var cue = /z/;\nassert.sameValue(cue.exec(label), null, \"probe\");\nfunction other(){}" = false := by kernel_rfl

theorem excluded_mismatch : accepted "var label; var cue = /z/;\nassert.sameValue(cue.exec(cue), null, \"probe\");\nfunction label(){}" = false := by kernel_rfl

theorem excluded_shadow : accepted "var assert; var cue = /z/;\nassert.sameValue(cue.exec(assert), null, \"probe\");\nfunction assert(){}" = false := by kernel_rfl

theorem excluded_same : accepted "var label; var label = /z/;\nassert.sameValue(label.exec(label), null, \"probe\");\nfunction label(){}" = false := by kernel_rfl

theorem excluded_no_semi : accepted "var label; var cue = /z/;\nassert.sameValue(cue.exec(label), null, \"probe\") function label(){}" = false := by kernel_rfl

theorem excluded_extra : accepted "var label; var cue = /z/;\nassert.sameValue(cue.exec(label), null, \"probe\");\nfunction label(){return 0;}" = false := by kernel_rfl

theorem excluded_params : accepted "var label; var cue = /z/;\nassert.sameValue(cue.exec(label), null, \"probe\");\nfunction label(a){}" = false := by kernel_rfl

theorem excluded_compare : accepted "var label; var cue = /y/;\nassert.sameValue(cue.test(label), cue.exec(label) === null, \"probe\");\nfunction label(){}" = false := by kernel_rfl

theorem excluded_reserved : accepted "var arguments; var cue = /z/;\nassert.sameValue(cue.exec(arguments), null, \"probe\");\nfunction arguments(){}" = false := by kernel_rfl

theorem excluded_invalid : accepted "var label; var cue = /z/;\nassert.sameValue(cue.exec(label), null, \"probe\");\nfunction label(){} function label(){}" = false := by kernel_rfl

end JsProof.Test262.RegExpFunction.Boundary

#print axioms JsProof.Test262.RegExpFunction.Boundary.excluded_tail
#print axioms JsProof.Test262.RegExpFunction.Boundary.excluded_initialized
#print axioms JsProof.Test262.RegExpFunction.Boundary.excluded_binding
#print axioms JsProof.Test262.RegExpFunction.Boundary.excluded_mismatch
#print axioms JsProof.Test262.RegExpFunction.Boundary.excluded_shadow
#print axioms JsProof.Test262.RegExpFunction.Boundary.excluded_same
#print axioms JsProof.Test262.RegExpFunction.Boundary.excluded_no_semi
#print axioms JsProof.Test262.RegExpFunction.Boundary.excluded_extra
#print axioms JsProof.Test262.RegExpFunction.Boundary.excluded_params
#print axioms JsProof.Test262.RegExpFunction.Boundary.excluded_compare
#print axioms JsProof.Test262.RegExpFunction.Boundary.excluded_reserved
#print axioms JsProof.Test262.RegExpFunction.Boundary.excluded_invalid
