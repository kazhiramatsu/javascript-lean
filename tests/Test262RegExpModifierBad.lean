import Test262RegExpModifier
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpModifier.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem bad_property : checked r#"var r=/(?m:^x)/;assert(r.multiline);"# = some false := by kernel_rfl

theorem bad_negative : checked r#"var r=new RegExp("(?-i:x)","i");assert(!r.ignoreCase);"# = some false := by kernel_rfl

theorem bad_local : checked r#"var r=/(?i:q)z/;assert(r.test("QZ"));"# = some false := by kernel_rfl

theorem bad_alternative : checked r#"var r=/(?s:x.)|y./;assert(r.test("y\n"));"# = some false := by kernel_rfl

theorem bad_nested : checked r#"var r=/(?i:x(?-i:y)z)/;assert(r.test("XYZ"));"# = some false := by kernel_rfl

theorem bad_position : checked r#"var r=/(?s:.)/y;assert(r.test("a"));assert(r.test("a"));"# = some false := by kernel_rfl

end JsProof.Test262.RegExpModifier.Controls

#print axioms JsProof.Test262.RegExpModifier.Controls.bad_property
#print axioms JsProof.Test262.RegExpModifier.Controls.bad_negative
#print axioms JsProof.Test262.RegExpModifier.Controls.bad_local
#print axioms JsProof.Test262.RegExpModifier.Controls.bad_alternative
#print axioms JsProof.Test262.RegExpModifier.Controls.bad_nested
#print axioms JsProof.Test262.RegExpModifier.Controls.bad_position
