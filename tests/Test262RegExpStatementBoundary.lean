import Test262RegExpStatement
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpStatement.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_object : accepted "({size: 17})/yz/g;" = false := by kernel_rfl

theorem excluded_expression : accepted "(function f(){})/1/g;" = false := by kernel_rfl

theorem excluded_alias : accepted "function RegExp(){} /x/;" = false := by kernel_rfl

theorem excluded_class : accepted "class Choice { field = 1; } /x/;" = false := by kernel_rfl

theorem excluded_label : accepted "{size: 17, other:24}/yz/;" = false := by kernel_rfl

theorem excluded_body : accepted "function f(){throw 5;} /x/;" = false := by kernel_rfl

theorem excluded_flags : accepted "{}/x/gg;" = false := by kernel_rfl

theorem excluded_separator : accepted "class C {}; /x/;" = false := by kernel_rfl

theorem excluded_extra : accepted "class C {}/x/; i++;" = false := by kernel_rfl

theorem excluded_incomplete : accepted "function f(){} /x;" = false := by kernel_rfl

end JsProof.Test262.RegExpStatement.Boundary

#print axioms JsProof.Test262.RegExpStatement.Boundary.excluded_object
#print axioms JsProof.Test262.RegExpStatement.Boundary.excluded_expression
#print axioms JsProof.Test262.RegExpStatement.Boundary.excluded_alias
#print axioms JsProof.Test262.RegExpStatement.Boundary.excluded_class
#print axioms JsProof.Test262.RegExpStatement.Boundary.excluded_label
#print axioms JsProof.Test262.RegExpStatement.Boundary.excluded_body
#print axioms JsProof.Test262.RegExpStatement.Boundary.excluded_flags
#print axioms JsProof.Test262.RegExpStatement.Boundary.excluded_separator
#print axioms JsProof.Test262.RegExpStatement.Boundary.excluded_extra
#print axioms JsProof.Test262.RegExpStatement.Boundary.excluded_incomplete
