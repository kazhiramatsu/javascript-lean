import Test262RegExpModifier
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpModifier.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_empty : accepted "/(?-:x)/;" = false := by kernel_rfl

theorem excluded_duplicate : accepted "/(?ss:x)/;" = false := by kernel_rfl

theorem excluded_conflict : accepted "/(?m-m:x)/;" = false := by kernel_rfl

theorem excluded_repeat_off : accepted "/(?-ii:x)/;" = false := by kernel_rfl

theorem excluded_unrelated : accepted "/(?g:x)/;" = false := by kernel_rfl

theorem excluded_outside : accepted "/(?i:x)/ii;" = false := by kernel_rfl

theorem excluded_shadow : accepted "var RegExp=/(?s-:)/;assert(!RegExp.dotAll);" = false := by kernel_rfl

theorem excluded_alias : accepted "var r=/(?s:)/;assert(!other.dotAll);" = false := by kernel_rfl

theorem excluded_harness : accepted "var assert=/(?s:)/;assert(!assert.dotAll);" = false := by kernel_rfl

theorem excluded_unresolved : accepted "var r=/(?s:)/;assert(r.test(subject));" = false := by kernel_rfl

theorem excluded_trailing : accepted "/(?i:x)/;run();" = false := by kernel_rfl

theorem excluded_unused : accepted "var a=/(?m:x)/;" = false := by kernel_rfl

theorem excluded_tail : accepted "var a=/(?m:x)/;assert(a.test(\"x\"));var b=/x/;assert(a.test(\"x\"));" = false := by kernel_rfl

theorem excluded_dynamic : accepted "new RegExp(source, \"i\");" = false := by kernel_rfl

end JsProof.Test262.RegExpModifier.Boundary

#print axioms JsProof.Test262.RegExpModifier.Boundary.excluded_empty
#print axioms JsProof.Test262.RegExpModifier.Boundary.excluded_duplicate
#print axioms JsProof.Test262.RegExpModifier.Boundary.excluded_conflict
#print axioms JsProof.Test262.RegExpModifier.Boundary.excluded_repeat_off
#print axioms JsProof.Test262.RegExpModifier.Boundary.excluded_unrelated
#print axioms JsProof.Test262.RegExpModifier.Boundary.excluded_outside
#print axioms JsProof.Test262.RegExpModifier.Boundary.excluded_shadow
#print axioms JsProof.Test262.RegExpModifier.Boundary.excluded_alias
#print axioms JsProof.Test262.RegExpModifier.Boundary.excluded_harness
#print axioms JsProof.Test262.RegExpModifier.Boundary.excluded_unresolved
#print axioms JsProof.Test262.RegExpModifier.Boundary.excluded_trailing
#print axioms JsProof.Test262.RegExpModifier.Boundary.excluded_unused
#print axioms JsProof.Test262.RegExpModifier.Boundary.excluded_tail
#print axioms JsProof.Test262.RegExpModifier.Boundary.excluded_dynamic
