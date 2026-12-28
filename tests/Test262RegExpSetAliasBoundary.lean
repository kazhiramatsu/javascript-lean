import Test262RegExpSetAlias
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpSetAlias.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_no_u : accepted "/\\p{Hex}/;" = false := by kernel_rfl

theorem excluded_mixed : accepted "/[\\p{Hex}]/uv;" = false := by kernel_rfl

theorem excluded_ignore : accepted "/\\p{Hex}/iu;" = false := by kernel_rfl

theorem excluded_braced : accepted "/\\p{hex}/u;" = false := by kernel_rfl

theorem excluded_near : accepted "/\\p{Hex_digit}/u;" = false := by kernel_rfl

theorem excluded_spaces : accepted "/\\p{scx= Unknown}/u;" = false := by kernel_rfl

theorem excluded_prefix : accepted "/\\p{scx=ZzzzA}/u;" = false := by kernel_rfl

theorem excluded_empty : accepted "/\\p{}/u;" = false := by kernel_rfl

theorem excluded_terminal : accepted "/\\P{Hex/u;" = false := by kernel_rfl

theorem excluded_nested : accepted "/[/[x]]/;" = false := by kernel_rfl

theorem excluded_range : accepted "/[a-f]/;" = false := by kernel_rfl

theorem excluded_escape : accepted "/[\\s]/u;" = false := by kernel_rfl

theorem excluded_sequence : accepted "/\\p{Hex}\\P{Hex}/u;" = false := by kernel_rfl

theorem excluded_outside : accepted "/\\//;" = false := by kernel_rfl

theorem excluded_subject : accepted "assert(/[/]/.test(value));" = false := by kernel_rfl

theorem excluded_comment : accepted "// double slash" = false := by kernel_rfl

theorem excluded_trailing : accepted "/[/]/; push();" = false := by kernel_rfl

end JsProof.Test262.RegExpSetAlias.Boundary

#print axioms JsProof.Test262.RegExpSetAlias.Boundary.excluded_no_u
#print axioms JsProof.Test262.RegExpSetAlias.Boundary.excluded_mixed
#print axioms JsProof.Test262.RegExpSetAlias.Boundary.excluded_ignore
#print axioms JsProof.Test262.RegExpSetAlias.Boundary.excluded_braced
#print axioms JsProof.Test262.RegExpSetAlias.Boundary.excluded_near
#print axioms JsProof.Test262.RegExpSetAlias.Boundary.excluded_spaces
#print axioms JsProof.Test262.RegExpSetAlias.Boundary.excluded_prefix
#print axioms JsProof.Test262.RegExpSetAlias.Boundary.excluded_empty
#print axioms JsProof.Test262.RegExpSetAlias.Boundary.excluded_terminal
#print axioms JsProof.Test262.RegExpSetAlias.Boundary.excluded_nested
#print axioms JsProof.Test262.RegExpSetAlias.Boundary.excluded_range
#print axioms JsProof.Test262.RegExpSetAlias.Boundary.excluded_escape
#print axioms JsProof.Test262.RegExpSetAlias.Boundary.excluded_sequence
#print axioms JsProof.Test262.RegExpSetAlias.Boundary.excluded_outside
#print axioms JsProof.Test262.RegExpSetAlias.Boundary.excluded_subject
#print axioms JsProof.Test262.RegExpSetAlias.Boundary.excluded_comment
#print axioms JsProof.Test262.RegExpSetAlias.Boundary.excluded_trailing
