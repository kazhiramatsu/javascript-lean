import Test262RegExpLink
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpLink.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem linked_forward : checked r#"assert(/\k<label>(?<label>z+)/u.test("xxzz"));"# = some true := by kernel_rfl

theorem linked_decimal : checked r#"assert(/\2(a)(b)/u.test("ab"));"# = some true := by kernel_rfl

theorem linked_skipped : checked r#"assert(/(?<lead>z)?b\k<lead>/.test("b"));"# = some true := by kernel_rfl

theorem linked_escaped : checked r#"assert(/\k<\u0066oo>(?<foo>x)\k<foo>/.test("xx"));"# = some true := by kernel_rfl

theorem linked_halves : checked r#"assert.sameValue(/(.+).*\1/u.test("\ud83d\ude00\ud83d"),false);"# = some true := by kernel_rfl

theorem linked_units : checked r#"assert(/(.+).*\1/.test("\ud83d\ude00\ud83d"));"# = some true := by kernel_rfl

theorem linked_astral : checked r#"assert(/(.)\1/u.test("😀😀"));"# = some true := by kernel_rfl

end JsProof.Test262.RegExpLink.Controls

#print axioms JsProof.Test262.RegExpLink.Controls.linked_forward
#print axioms JsProof.Test262.RegExpLink.Controls.linked_decimal
#print axioms JsProof.Test262.RegExpLink.Controls.linked_skipped
#print axioms JsProof.Test262.RegExpLink.Controls.linked_escaped
#print axioms JsProof.Test262.RegExpLink.Controls.linked_halves
#print axioms JsProof.Test262.RegExpLink.Controls.linked_units
#print axioms JsProof.Test262.RegExpLink.Controls.linked_astral
