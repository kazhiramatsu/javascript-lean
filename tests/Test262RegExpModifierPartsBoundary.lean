import Test262RegExpModifierParts
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpModifierParts.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_shadow : accepted "var a=/z/;\nassert(a.test('z'));\nvar a=/x/;\nassert(a.test('x'));" = false := by kernel_rfl

theorem excluded_read : accepted "var a=/z/;\nassert(b.test('z'));" = false := by kernel_rfl

theorem excluded_partial : accepted "var a=/z/;\nassert(a.test('z')" = false := by kernel_rfl

theorem excluded_tail : accepted "var a=/z/;\nassert(a.test('z'));\nsneak();" = false := by kernel_rfl

theorem split_throw : read 0 ["throw","\nx;"] = none := by kernel_rfl

theorem split_statement : read 0 ["var z =","\n/x/;"] = none := by kernel_rfl

theorem missing_line : scanAt 1 1 ";" = none := by kernel_rfl

theorem continued_after_cr : scanAt 7 2 "\r;" = some [⟨.semi,8,true⟩] := by kernel_rfl

theorem changed_bytes : lex [";"] ";;" = reject "syntax" "mismatched RegExp modifier segments" :=
  by kernel_rfl

end JsProof.Test262.RegExpModifierParts.Boundary

#print axioms JsProof.Test262.RegExpModifierParts.Boundary.excluded_shadow
#print axioms JsProof.Test262.RegExpModifierParts.Boundary.excluded_read
#print axioms JsProof.Test262.RegExpModifierParts.Boundary.excluded_partial
#print axioms JsProof.Test262.RegExpModifierParts.Boundary.excluded_tail

#print axioms JsProof.Test262.RegExpModifierParts.Boundary.split_throw
#print axioms JsProof.Test262.RegExpModifierParts.Boundary.split_statement
#print axioms JsProof.Test262.RegExpModifierParts.Boundary.missing_line
#print axioms JsProof.Test262.RegExpModifierParts.Boundary.continued_after_cr
#print axioms JsProof.Test262.RegExpModifierParts.Boundary.changed_bytes
