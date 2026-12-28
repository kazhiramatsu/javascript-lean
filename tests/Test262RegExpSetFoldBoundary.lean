import Test262RegExpSetFold
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpSetFold.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_nested : accepted "/[[abc]--a]/iv;" = false := by kernel_rfl

theorem excluded_malformed : accepted "/[\\q{SK}/vi;" = false := by kernel_rfl

theorem excluded_bad_op : accepted "/[a--]/v;" = false := by kernel_rfl

theorem excluded_mixed : accepted "/[a--b&&c]/iv;" = false := by kernel_rfl

theorem excluded_unicode : accepted "/\\P{ASCII}/iu;" = false := by kernel_rfl

theorem excluded_duplicate : accepted "/\\p{ASCII}/ivv;" = false := by kernel_rfl

theorem excluded_escape : accepted "/\\p{ascii}/v;" = false := by kernel_rfl

theorem excluded_property : accepted "/\\p{Lu}/v;" = false := by kernel_rfl

theorem excluded_negative : accepted "/[^\\q{ab}]/iv;" = false := by kernel_rfl

theorem excluded_empty : accepted "/[\\q{}]/v;" = false := by kernel_rfl

theorem excluded_length : accepted "/[\\q{ab}--a]/iv;" = false := by kernel_rfl

theorem excluded_bar : accepted "/[\\q{a|b}]/v;" = false := by kernel_rfl

theorem excluded_outer : accepted "/\\q{a}/iv;" = false := by kernel_rfl

theorem excluded_postfix : accepted "/[a]/v.test(\"a\");" = false := by kernel_rfl

theorem excluded_range : accepted "/[a-z]/iv;" = false := by kernel_rfl

theorem excluded_subject : accepted "assert(/[A]/iv.test(\"ΩA\"));" = false := by kernel_rfl

theorem excluded_split : accepted "assert(/[a]/v.test(\"\\uD800\"));" = false := by kernel_rfl

theorem excluded_misbound : accepted "/^[a]/vi;" = false := by kernel_rfl

theorem excluded_unknown : accepted "/[a]/iv; foo();" = false := by kernel_rfl

theorem excluded_value : accepted "assert.sameValue(/[a]/v.test(\"b\"),false,x);" = false := by kernel_rfl

end JsProof.Test262.RegExpSetFold.Boundary

#print axioms JsProof.Test262.RegExpSetFold.Boundary.excluded_nested
#print axioms JsProof.Test262.RegExpSetFold.Boundary.excluded_malformed
#print axioms JsProof.Test262.RegExpSetFold.Boundary.excluded_bad_op
#print axioms JsProof.Test262.RegExpSetFold.Boundary.excluded_mixed
#print axioms JsProof.Test262.RegExpSetFold.Boundary.excluded_unicode
#print axioms JsProof.Test262.RegExpSetFold.Boundary.excluded_duplicate
#print axioms JsProof.Test262.RegExpSetFold.Boundary.excluded_escape
#print axioms JsProof.Test262.RegExpSetFold.Boundary.excluded_property
#print axioms JsProof.Test262.RegExpSetFold.Boundary.excluded_negative
#print axioms JsProof.Test262.RegExpSetFold.Boundary.excluded_empty
#print axioms JsProof.Test262.RegExpSetFold.Boundary.excluded_length
#print axioms JsProof.Test262.RegExpSetFold.Boundary.excluded_bar
#print axioms JsProof.Test262.RegExpSetFold.Boundary.excluded_outer
#print axioms JsProof.Test262.RegExpSetFold.Boundary.excluded_postfix
#print axioms JsProof.Test262.RegExpSetFold.Boundary.excluded_range
#print axioms JsProof.Test262.RegExpSetFold.Boundary.excluded_subject
#print axioms JsProof.Test262.RegExpSetFold.Boundary.excluded_split
#print axioms JsProof.Test262.RegExpSetFold.Boundary.excluded_misbound
#print axioms JsProof.Test262.RegExpSetFold.Boundary.excluded_unknown
#print axioms JsProof.Test262.RegExpSetFold.Boundary.excluded_value
