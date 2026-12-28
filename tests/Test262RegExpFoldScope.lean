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

theorem scope_lower : checked r#"var p=/(?i:\x61)b/;assert(p.test("Ab"));assert(!p.test("AB"));assert(!p.ignoreCase);"# = some true := by kernel_rfl

theorem scope_upper : checked r#"var p=/(?-i:\u{0061})b/iu;assert(p.test("aB"));assert(!p.test("Ab"));assert(p.ignoreCase);"# = some true := by kernel_rfl

theorem scope_nested : checked r#"var p=/(?i:x(?-i:y)z)/u;assert(p.test("XyZ"));assert(!p.test("XYZ"));"# = some true := by kernel_rfl

theorem scope_ascii : checked r#"var p=new RegExp("(?i-:\\u004B)", "u");assert(p.test("k"));assert(!p.test("x"));assert(p.unicode);"# = some true := by kernel_rfl

end JsProof.Test262.RegExpFold.Controls

#print axioms JsProof.Test262.RegExpFold.Controls.scope_lower
#print axioms JsProof.Test262.RegExpFold.Controls.scope_upper
#print axioms JsProof.Test262.RegExpFold.Controls.scope_nested
#print axioms JsProof.Test262.RegExpFold.Controls.scope_ascii
