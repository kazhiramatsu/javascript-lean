import Test262RegExpEscape
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpEscape.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_mutable : accepted "let s='3a7';assert.sameValue(RegExp.escape('3a7'),'\\\\x33a7','derived');" = false := by kernel_rfl

theorem excluded_shadow : accepted "const RegExp='a';assert.sameValue(RegExp.escape('3a7'),'\\\\x33a7','derived');" = false := by kernel_rfl

theorem excluded_constructor : accepted "const String='a';assert.sameValue(RegExp.escape('3a7'),'\\\\x33a7','derived');" = false := by kernel_rfl

theorem excluded_assert : accepted "const assert='a';assert.sameValue(RegExp.escape('3a7'),'\\\\x33a7','derived');" = false := by kernel_rfl

theorem excluded_duplicate : accepted "const s='a';const s='b';assert.sameValue(RegExp.escape('3a7'),'\\\\x33a7','derived');" = false := by kernel_rfl

theorem excluded_forward : accepted "const t=s;const s='a';assert.sameValue(RegExp.escape('3a7'),'\\\\x33a7','derived');" = false := by kernel_rfl

theorem excluded_self : accepted "const x=x;assert.sameValue(RegExp.escape('3a7'),'\\\\x33a7','derived');" = false := by kernel_rfl

theorem excluded_missing : accepted "assert.sameValue(RegExp.escape(x),'');" = false := by kernel_rfl

theorem excluded_scope : accepted "assert.sameValue(RegExp.escape(''),y);const y='';" = false := by kernel_rfl

theorem excluded_substitution : accepted "assert.sameValue(RegExp.escape(`${x}`),'');" = false := by kernel_rfl

theorem excluded_message : accepted "assert.sameValue(RegExp.escape(''),'',bad());" = false := by kernel_rfl

theorem excluded_extra : accepted "assert.sameValue(RegExp.escape('3a7'),'\\\\x33a7','derived');run();" = false := by kernel_rfl

theorem excluded_oversized : accepted "const x=String.fromCharCode(65536);assert.sameValue(RegExp.escape('3a7'),'\\\\x33a7','derived');" = false := by kernel_rfl

theorem excluded_new_call : accepted "assert.sameValue(new RegExp.escape(''),'');" = false := by kernel_rfl

theorem excluded_no_probe : accepted "const x='';" = false := by kernel_rfl

end JsProof.Test262.RegExpEscape.Boundary

#print axioms JsProof.Test262.RegExpEscape.Boundary.excluded_mutable
#print axioms JsProof.Test262.RegExpEscape.Boundary.excluded_shadow
#print axioms JsProof.Test262.RegExpEscape.Boundary.excluded_constructor
#print axioms JsProof.Test262.RegExpEscape.Boundary.excluded_assert
#print axioms JsProof.Test262.RegExpEscape.Boundary.excluded_duplicate
#print axioms JsProof.Test262.RegExpEscape.Boundary.excluded_forward
#print axioms JsProof.Test262.RegExpEscape.Boundary.excluded_self
#print axioms JsProof.Test262.RegExpEscape.Boundary.excluded_missing
#print axioms JsProof.Test262.RegExpEscape.Boundary.excluded_scope
#print axioms JsProof.Test262.RegExpEscape.Boundary.excluded_substitution
#print axioms JsProof.Test262.RegExpEscape.Boundary.excluded_message
#print axioms JsProof.Test262.RegExpEscape.Boundary.excluded_extra
#print axioms JsProof.Test262.RegExpEscape.Boundary.excluded_oversized
#print axioms JsProof.Test262.RegExpEscape.Boundary.excluded_new_call
#print axioms JsProof.Test262.RegExpEscape.Boundary.excluded_no_probe
