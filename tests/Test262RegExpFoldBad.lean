import Test262RegExpFold
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpFold.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem bad_brace : checked r#"var x=/(?-i:\u{0061})/iu;assert(x.test("A"));"# = some false := by kernel_rfl

theorem bad_scope : checked r#"var x=/(?i:x)y/u;assert(x.test("XY"));"# = some false := by kernel_rfl

theorem bad_long : checked r#"var x=/(?i:\W)/u;assert(x.test("\u017f"));"# = some false := by kernel_rfl

theorem bad_end : checked r#"var x=/(?i:\B)/u;assert(x.test("\u212a"));"# = some false := by kernel_rfl

theorem bad_plain : checked r#"var x=/(?i:\b)/;assert(x.test("\u212a"));"# = some false := by kernel_rfl

theorem bad_complement : checked r#"var x=/(?i:\P{Lu})/v;assert(x.test("z"));"# = some false := by kernel_rfl

theorem bad_getter : checked r#"var x=/(?i:x)/u;assert(x.ignoreCase);"# = some false := by kernel_rfl

end JsProof.Test262.RegExpFold.Controls

#print axioms JsProof.Test262.RegExpFold.Controls.bad_brace
#print axioms JsProof.Test262.RegExpFold.Controls.bad_scope
#print axioms JsProof.Test262.RegExpFold.Controls.bad_long
#print axioms JsProof.Test262.RegExpFold.Controls.bad_end
#print axioms JsProof.Test262.RegExpFold.Controls.bad_plain
#print axioms JsProof.Test262.RegExpFold.Controls.bad_complement
#print axioms JsProof.Test262.RegExpFold.Controls.bad_getter
