import Test262RegExpAlternative
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpAlternative.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_same_arm : accepted "assert.sameValue(\"yx\".replace(/(?<z>x)(?<z>y)/,\"$<side>/$1/$2\"),\"y//yx\");" = false := by kernel_rfl

theorem excluded_bad_name : accepted "assert.sameValue(\"yx\".replace(/(?<1>x)/,\"$<side>/$1/$2\"),\"y//yx\");" = false := by kernel_rfl

theorem excluded_flag : accepted "assert.sameValue(\"yx\".replace(/(?<z>.)/gg,\"$<side>/$1/$2\"),\"y//yx\");" = false := by kernel_rfl

theorem excluded_flag_index : accepted "assert.sameValue(\"yx\".replace(/(?<z>.)/d,\"$<side>/$1/$2\"),\"y//yx\");" = false := by kernel_rfl

theorem excluded_empty_arm : accepted "assert.sameValue(\"yx\".replace(/x|/,\"$<side>/$1/$2\"),\"y//yx\");" = false := by kernel_rfl

theorem excluded_nested : accepted "assert.sameValue(\"yx\".replace(/((?<s>y))/,\"$<side>/$1/$2\"),\"y//yx\");" = false := by kernel_rfl

theorem excluded_wrong_method : accepted "assert.sameValue(\"yx\".split(/(?<side>x)|(?<side>y)/,\"$<side>/$1/$2\"),\"y//yx\");" = false := by kernel_rfl

theorem excluded_extra : accepted "assert.sameValue(\"yx\".replace(/(?<side>x)|(?<side>y)/,\"$<side>/$1/$2\"),\"y//yx\");assert(false);" = false := by kernel_rfl

end JsProof.Test262.RegExpAlternative.Boundary

#print axioms JsProof.Test262.RegExpAlternative.Boundary.excluded_same_arm
#print axioms JsProof.Test262.RegExpAlternative.Boundary.excluded_bad_name
#print axioms JsProof.Test262.RegExpAlternative.Boundary.excluded_flag
#print axioms JsProof.Test262.RegExpAlternative.Boundary.excluded_flag_index
#print axioms JsProof.Test262.RegExpAlternative.Boundary.excluded_empty_arm
#print axioms JsProof.Test262.RegExpAlternative.Boundary.excluded_nested
#print axioms JsProof.Test262.RegExpAlternative.Boundary.excluded_wrong_method
#print axioms JsProof.Test262.RegExpAlternative.Boundary.excluded_extra
