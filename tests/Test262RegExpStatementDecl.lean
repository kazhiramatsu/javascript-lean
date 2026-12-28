import Test262RegExpStatement
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpStatement.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem decl_function : checked r#"function build(){} /fresh/y;"# = some true := by kernel_rfl

theorem decl_class : checked r#"class Capsule {}/9/;"# = some true := by kernel_rfl

theorem decl_break : checked r#"class Box {}
/Box/s;"# = some true := by kernel_rfl

theorem decl_fnword : checked r#"function lengthOf() { /*empty*/ }/item/ms;"# = some true := by kernel_rfl

end JsProof.Test262.RegExpStatement.Controls

#print axioms JsProof.Test262.RegExpStatement.Controls.decl_function
#print axioms JsProof.Test262.RegExpStatement.Controls.decl_class
#print axioms JsProof.Test262.RegExpStatement.Controls.decl_break
#print axioms JsProof.Test262.RegExpStatement.Controls.decl_fnword
