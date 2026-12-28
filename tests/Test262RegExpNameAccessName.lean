import Test262RegExpNameAccess
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpNameAccess.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem name_literal : checked r#"assert.sameValue("x", /(?<δ>x)/.exec("axc").groups.\u03b4);
assert.sameValue("x", /(?<\u{3B4}>x)/u.exec("axc").groups.δ);"# = some true := by kernel_rfl

theorem name_join : checked r#"assert.sameValue("x", /(?<_\u200d>x)/.exec("axc").groups._\u200D);"# = some true := by kernel_rfl

theorem name_emoji : checked r#"assert.sameValue("🦉", /(?<tag>.)/u.exec("🦉").groups.tag);"# = some true := by kernel_rfl

theorem name_units : checked r#"assert.sameValue("\uD83E", /(?<tag>.)/.exec("🦉").groups.tag);"# = some true := by kernel_rfl

theorem name_fixed : checked r#"assert.sameValue("x", /(?<\uD801\uDC28>x)/.exec("axc").groups.𐐨);"# = some true := by kernel_rfl

theorem name_braced : checked r#"assert.sameValue("x", /(?<𐐨>x)/u.exec("axc").groups.\u{10428});"# = some true := by kernel_rfl

theorem name_digit : checked r#"assert.sameValue("x", /(?<a\uD835\uDFEE>x)/u.exec("axc").groups.a𝟮);"# = some true := by kernel_rfl

theorem name_proto : checked r#"assert.sameValue("x", /(?<__proto__>x)/.exec("axc").groups.__proto__);"# = some true := by kernel_rfl

end JsProof.Test262.RegExpNameAccess.Controls

#print axioms JsProof.Test262.RegExpNameAccess.Controls.name_literal
#print axioms JsProof.Test262.RegExpNameAccess.Controls.name_join
#print axioms JsProof.Test262.RegExpNameAccess.Controls.name_emoji
#print axioms JsProof.Test262.RegExpNameAccess.Controls.name_units
#print axioms JsProof.Test262.RegExpNameAccess.Controls.name_fixed
#print axioms JsProof.Test262.RegExpNameAccess.Controls.name_braced
#print axioms JsProof.Test262.RegExpNameAccess.Controls.name_digit
#print axioms JsProof.Test262.RegExpNameAccess.Controls.name_proto
