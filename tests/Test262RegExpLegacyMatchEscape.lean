import Test262RegExpLegacyMatch
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpLegacyMatch.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem escape_short : checked r#"assert(/\x4/.test("x4")); assert(!/\u41/.test("A"));"# = some true := by kernel_rfl

theorem escape_decimal : checked r#"var hit; hit = /(.)(.)\2/.exec("pqq"); assert.sameValue(hit[0], "pqq");"# = some true := by kernel_rfl

theorem escape_octal : checked r#"assert.sameValue(/(z)\2/.exec("z\x02")[0], "z\x02");"# = some true := by kernel_rfl

theorem escape_forward : checked r#"assert(/\1(z)/.test("z"));"# = some true := by kernel_rfl

theorem escape_large : checked r#"assert.sameValue(/\413/.exec("!3")[0], "!3");"# = some true := by kernel_rfl

theorem escape_zero : checked r#"assert.sameValue(/\0004/.exec("\x004")[0], "\x004");"# = some true := by kernel_rfl

end JsProof.Test262.RegExpLegacyMatch.Controls

#print axioms JsProof.Test262.RegExpLegacyMatch.Controls.escape_short
#print axioms JsProof.Test262.RegExpLegacyMatch.Controls.escape_decimal
#print axioms JsProof.Test262.RegExpLegacyMatch.Controls.escape_octal
#print axioms JsProof.Test262.RegExpLegacyMatch.Controls.escape_forward
#print axioms JsProof.Test262.RegExpLegacyMatch.Controls.escape_large
#print axioms JsProof.Test262.RegExpLegacyMatch.Controls.escape_zero
