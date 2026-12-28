import Test262RegExpLegacyBehind
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpLegacyBehind.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem past_k : checked r#"assert(/\k(?<=ak)b/.test("aakb")); assert(!/\k(?<!ak)b/.test("aakb"));"# = some true := by kernel_rfl

theorem past_repeat : checked r#"assert(/(?<=xy)\k<a>/.test("yxk<a>xyk<a>"));"# = some true := by kernel_rfl

theorem past_start : checked r#"assert(/(?<!\k<a>)\k<a>/.test("k<a>"));"# = some true := by kernel_rfl

theorem past_boundary : checked r#"assert(!/(?<=\x61b)c/.test("bc")); assert(/(?<=\x61b)c/.test("abc"));"# = some true := by kernel_rfl

theorem past_escape : checked r#"assert(/(?<=\()a\)/.test("(a)"));"# = some true := by kernel_rfl

end JsProof.Test262.RegExpLegacyBehind.Controls

#print axioms JsProof.Test262.RegExpLegacyBehind.Controls.past_k
#print axioms JsProof.Test262.RegExpLegacyBehind.Controls.past_repeat
#print axioms JsProof.Test262.RegExpLegacyBehind.Controls.past_start
#print axioms JsProof.Test262.RegExpLegacyBehind.Controls.past_boundary
#print axioms JsProof.Test262.RegExpLegacyBehind.Controls.past_escape
