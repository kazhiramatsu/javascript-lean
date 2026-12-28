import Test262RegExpQuoteUnicode
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpQuoteUnicode.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem units_pair : checked r#"var rx;
rx = eval("/" + /\uD83D\uDC08/u.source + "/u");
assert.sameValue(rx.test("🐈"),true);"# = some true := by kernel_rfl

theorem units_braced : checked r#"var rx;
rx = eval("/" + /\u{1F408}/u.source + "/u");
assert.sameValue(rx.test("\ud83d\udc08"),true);"# = some true := by kernel_rfl

theorem units_mix : checked r#"var rx;
rx = eval("/" + /\uD83D\uDC08/u.source + "/u");
assert.sameValue(rx.test("🐈"),true);
rx = eval("/" + /\u{1F408}/u.source + "/u");
assert.sameValue(rx.test("\ud83d\udc08"),true);"# = some true := by kernel_rfl

theorem units_lone : checked r#"var rx;
rx = eval("/" + /\uD83D/u.source + "/u");
assert.sameValue(rx.test("\ud83d"),true);"# = some true := by kernel_rfl

theorem units_half : checked r#"var rx;
rx = eval("/" + /\ud83d/u.source + "/u");
assert.sameValue(rx.test("🐈"),false);"# = some true := by kernel_rfl

theorem units_prefix : checked r#"var rx;
rx = eval("/" + /\u{1F408}/u.source + "/u");
assert.sameValue(rx.test("x🐈y"),true);"# = some true := by kernel_rfl

end JsProof.Test262.RegExpQuoteUnicode.Controls

#print axioms JsProof.Test262.RegExpQuoteUnicode.Controls.units_pair
#print axioms JsProof.Test262.RegExpQuoteUnicode.Controls.units_braced
#print axioms JsProof.Test262.RegExpQuoteUnicode.Controls.units_mix
#print axioms JsProof.Test262.RegExpQuoteUnicode.Controls.units_lone
#print axioms JsProof.Test262.RegExpQuoteUnicode.Controls.units_half
#print axioms JsProof.Test262.RegExpQuoteUnicode.Controls.units_prefix
