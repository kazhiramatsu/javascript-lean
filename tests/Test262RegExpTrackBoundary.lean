import Test262RegExpTrack
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpTrack.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_collision : accepted "assert(/(?<a>x)(?<a>y)/.test(\"xy\"));" = false := by kernel_rfl

theorem excluded_nested : accepted "assert(/(?<a>(?<a>x)|y)/.test(\"y\"));" = false := by kernel_rfl

theorem excluded_outside : accepted "assert(/(?:(?<a>x)|y)(?<a>y)/.test(\"xy\"));" = false := by kernel_rfl

theorem excluded_alias : accepted "assert(/(?<a>x)(?<\\u0061>y)/.test(\"xy\"));" = false := by kernel_rfl

theorem excluded_unknown : accepted "assert(/(?<a>x)\\k<z>/.test(\"x\"));" = false := by kernel_rfl

theorem excluded_unclosed : accepted "assert(/(?<a>x/.test(\"x\"));" = false := by kernel_rfl

theorem excluded_flags : accepted "assert(/(?<a>x)/i.test(\"X\"));" = false := by kernel_rfl

theorem excluded_ranged : accepted "assert(/(?<a>x){1,3}/.test(\"x\"));" = false := by kernel_rfl

theorem excluded_wildcard : accepted "assert(/(?<a>.)/.test(\"x\"));" = false := by kernel_rfl

theorem excluded_punctuation : accepted "assert(/(?<a>x)/.test(\"x\"))" = false := by kernel_rfl

theorem excluded_lexical : accepted "let r = /(?<a>x)/.test(\"x\"); assert(r); let r = /(?<a>y)/.test(\"y\"); assert(r);" = false := by kernel_rfl

theorem excluded_shadow : accepted "let assert = /(?<a>x)/.test(\"x\"); assert(assert);" = false := by kernel_rfl

theorem excluded_wrong_name : accepted "let a = /(?<a>x)/.test(\"x\"); assert(b);" = false := by kernel_rfl

theorem excluded_trailing : accepted "assert(/(?<a>x)/.test(\"x\")); f();" = false := by kernel_rfl

end JsProof.Test262.RegExpTrack.Boundary

#print axioms JsProof.Test262.RegExpTrack.Boundary.excluded_collision
#print axioms JsProof.Test262.RegExpTrack.Boundary.excluded_nested
#print axioms JsProof.Test262.RegExpTrack.Boundary.excluded_outside
#print axioms JsProof.Test262.RegExpTrack.Boundary.excluded_alias
#print axioms JsProof.Test262.RegExpTrack.Boundary.excluded_unknown
#print axioms JsProof.Test262.RegExpTrack.Boundary.excluded_unclosed
#print axioms JsProof.Test262.RegExpTrack.Boundary.excluded_flags
#print axioms JsProof.Test262.RegExpTrack.Boundary.excluded_ranged
#print axioms JsProof.Test262.RegExpTrack.Boundary.excluded_wildcard
#print axioms JsProof.Test262.RegExpTrack.Boundary.excluded_punctuation
#print axioms JsProof.Test262.RegExpTrack.Boundary.excluded_lexical
#print axioms JsProof.Test262.RegExpTrack.Boundary.excluded_shadow
#print axioms JsProof.Test262.RegExpTrack.Boundary.excluded_wrong_name
#print axioms JsProof.Test262.RegExpTrack.Boundary.excluded_trailing
