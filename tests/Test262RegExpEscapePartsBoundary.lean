import Test262RegExpEscapeParts
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpEscapeParts.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_shadow : accepted "const x='a';\nconst x='b';\nassert.sameValue(RegExp.escape(x),'');" = false := by kernel_rfl

theorem excluded_unbound : accepted "const a='';\nassert.sameValue(RegExp.escape(b),'');" = false := by kernel_rfl

theorem excluded_future : accepted "assert.sameValue(RegExp.escape(s),'');\nconst s='';" = false := by kernel_rfl

theorem excluded_tail : accepted "assert.sameValue(RegExp.escape(''),'');\nthrow 4;" = false := by kernel_rfl

end JsProof.Test262.RegExpEscapeParts.Boundary

#print axioms JsProof.Test262.RegExpEscapeParts.Boundary.excluded_shadow
#print axioms JsProof.Test262.RegExpEscapeParts.Boundary.excluded_unbound
#print axioms JsProof.Test262.RegExpEscapeParts.Boundary.excluded_future
#print axioms JsProof.Test262.RegExpEscapeParts.Boundary.excluded_tail
