import Test262RegExpCodePoint
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpCodePoint.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem unit_pair : checked r#"assert(/^[\ud83d\ude00-\ud83d\ude03]$/u.test("😀"));"# = some true := by kernel_rfl

theorem unit_split : checked r#"assert.sameValue(/^[\u{d83d}\u{de00}]$/u.test("😀"),false);"# = some true := by kernel_rfl

theorem unit_alone : checked r#"assert(/^[\u{d83d}\u{de00}]$/u.test("\ud83d"));"# = some true := by kernel_rfl

theorem unit_brace : checked r#"assert(/\u{0000001F600}{2}/u.test("😀😀"),"twice");"# = some true := by kernel_rfl

theorem unit_dot : checked r#"assert(/^.$/u.test("💠")); assert(/^\S$/u.test("💠"));"# = some true := by kernel_rfl

theorem unit_null : checked r#"assert(/^\0a$/u.test("\x00a"));"# = some true := by kernel_rfl

theorem unit_legacy : checked r#"assert.sameValue(/\u017f/i.test("S"),false);
assert(/\u017f/iu.test("S"));"# = some true := by kernel_rfl

theorem unit_exact : checked r#"assert.sameValue(/\u212A/u.test("k"),false); assert(/\u212A/iu.test("k"));"# = some true := by kernel_rfl

end JsProof.Test262.RegExpCodePoint.Controls

#print axioms JsProof.Test262.RegExpCodePoint.Controls.unit_pair
#print axioms JsProof.Test262.RegExpCodePoint.Controls.unit_split
#print axioms JsProof.Test262.RegExpCodePoint.Controls.unit_alone
#print axioms JsProof.Test262.RegExpCodePoint.Controls.unit_brace
#print axioms JsProof.Test262.RegExpCodePoint.Controls.unit_dot
#print axioms JsProof.Test262.RegExpCodePoint.Controls.unit_null
#print axioms JsProof.Test262.RegExpCodePoint.Controls.unit_legacy
#print axioms JsProof.Test262.RegExpCodePoint.Controls.unit_exact
