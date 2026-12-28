import Test262RegExpContext
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpContext.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_excess : accepted "assert(/(k)\\2/.test(\"k\"));" = false := by kernel_rfl

theorem excluded_octal : accepted "assert(/\\07/.test(\"x\"));" = false := by kernel_rfl

theorem excluded_duplicate : accepted "assert(/(?ii:k)/.test(\"k\"));" = false := by kernel_rfl

theorem excluded_mixed : accepted "assert(/(?is-i:k)/.test(\"k\"));" = false := by kernel_rfl

theorem excluded_bad_local : accepted "assert(/(?g:k)/.test(\"k\"));" = false := by kernel_rfl

theorem excluded_empty_modifiers : accepted "assert(/(?-:k)/.test(\"k\"));" = false := by kernel_rfl

theorem excluded_lookbehind : accepted "assert(/(?<=a)k/.test(\"ak\"));" = false := by kernel_rfl

theorem excluded_quantified : accepted "assert(/(?=a)*a/.test(\"a\"));" = false := by kernel_rfl

theorem excluded_unicode : accepted "assert(/\\b\\w/u.test(\"x\"));" = false := by kernel_rfl

theorem excluded_not_a_group : accepted "assert(/(?k)/.test(\"k\"));" = false := by kernel_rfl

theorem excluded_bad_char_escape : accepted "assert(/\\xzz/.test(\"xzz\"));" = false := by kernel_rfl

theorem excluded_shadow : accepted "var foo=\"s\";var foo=/s/.exec(foo);assert.sameValue(foo[0],\"s\");" = false := by kernel_rfl

end JsProof.Test262.RegExpContext.Boundary

#print axioms JsProof.Test262.RegExpContext.Boundary.excluded_excess
#print axioms JsProof.Test262.RegExpContext.Boundary.excluded_octal
#print axioms JsProof.Test262.RegExpContext.Boundary.excluded_duplicate
#print axioms JsProof.Test262.RegExpContext.Boundary.excluded_mixed
#print axioms JsProof.Test262.RegExpContext.Boundary.excluded_bad_local
#print axioms JsProof.Test262.RegExpContext.Boundary.excluded_empty_modifiers
#print axioms JsProof.Test262.RegExpContext.Boundary.excluded_lookbehind
#print axioms JsProof.Test262.RegExpContext.Boundary.excluded_quantified
#print axioms JsProof.Test262.RegExpContext.Boundary.excluded_unicode
#print axioms JsProof.Test262.RegExpContext.Boundary.excluded_not_a_group
#print axioms JsProof.Test262.RegExpContext.Boundary.excluded_bad_char_escape
#print axioms JsProof.Test262.RegExpContext.Boundary.excluded_shadow
