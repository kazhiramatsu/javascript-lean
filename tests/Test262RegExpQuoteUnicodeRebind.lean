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

theorem rebind_two : checked r#"var rx;
rx = eval("/" + /\u0061/u.source + "/u");
assert.sameValue(rx.test("a"),true);
rx = eval("/" + /\u{62}/u.source + "/u");
assert.sameValue(rx.test("b"),true);"# = some true := by kernel_rfl

theorem rebind_return : checked r#"var rx;
rx = eval("/" + /\u0061/u.source + "/u");
assert.sameValue(rx.test("a"),true);
rx = eval("/" + /\u{62}/u.source + "/u");
assert.sameValue(rx.test("b"),true);
rx = eval("/" + /\u0061/u.source + "/u");
assert.sameValue(rx.test("a"),true);"# = some true := by kernel_rfl

theorem rebind_miss : checked r#"var rx;
rx = eval("/" + /\u0061/u.source + "/u");
assert.sameValue(rx.test("a"),true);
rx = eval("/" + /\u{62}/u.source + "/u");
assert.sameValue(rx.test("a"),false);"# = some true := by kernel_rfl

end JsProof.Test262.RegExpQuoteUnicode.Controls

#print axioms JsProof.Test262.RegExpQuoteUnicode.Controls.rebind_two
#print axioms JsProof.Test262.RegExpQuoteUnicode.Controls.rebind_return
#print axioms JsProof.Test262.RegExpQuoteUnicode.Controls.rebind_miss
