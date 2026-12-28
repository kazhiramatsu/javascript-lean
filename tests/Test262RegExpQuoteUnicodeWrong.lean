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

theorem wrong_alias : checked r#"var rx;
rx = eval("/" + /\u0061/u.source + "/u");
assert.sameValue(rx.test("a"),true);
rx = eval("/" + /\u{62}/u.source + "/u");
assert.sameValue(rx.test("a"),true);"# = some false := by kernel_rfl

theorem wrong_pair : checked r#"var rx;
rx = eval("/" + /\uD83D\uDC08/u.source + "/u");
assert.sameValue(rx.test("\uD83D"),true);"# = some false := by kernel_rfl

theorem wrong_last : checked r#"var rx;
rx = eval("/" + /\uD83D\uDC08/u.source + "/u");
assert.sameValue(rx.test("🐈"),true);
rx = eval("/" + /\u{1f4a1}/u.source + "/u");
assert.sameValue(rx.test("🐈"),true);"# = some false := by kernel_rfl

end JsProof.Test262.RegExpQuoteUnicode.Controls

#print axioms JsProof.Test262.RegExpQuoteUnicode.Controls.wrong_alias
#print axioms JsProof.Test262.RegExpQuoteUnicode.Controls.wrong_pair
#print axioms JsProof.Test262.RegExpQuoteUnicode.Controls.wrong_last
