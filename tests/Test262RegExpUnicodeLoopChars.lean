import Test262RegExpUnicodeLoop
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpUnicodeLoop.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem chars_range : checked r#"function letter(t){ return ('A'<=t&&t<='Z')||('a'<=t&&t<='z'); }
for(var n=0x40;n<=0x43;++n){var s=String.fromCharCode(n);if(!letter(s)){assert.throws(SyntaxError,function(){RegExp("\\c"+s,'u');},'found '+s+'!');}}"# = some true := by kernel_rfl

theorem chars_skip : checked r#"function letter(t){ return ('A'<=t&&t<='Z')||('a'<=t&&t<='z'); }
for(var n=96;n<=98;++n){var s=String.fromCharCode(n);if(!letter(s)){assert.throws(SyntaxError,function(){RegExp("[\\c"+s+"]",'u');},'found '+s+'!');}}"# = some true := by kernel_rfl

theorem chars_adjacent : checked r#"function letter(t){ return ('A'<=t&&t<='Z')||('a'<=t&&t<='z'); }
assert.throws(SyntaxError,function(){RegExp("\\c","u");},"syntax");
for(var n=48;n<=49;++n){var s=String.fromCharCode(n);if(!letter(s)){assert.throws(SyntaxError,function(){RegExp("\\c"+s,'u');},'found '+s+'!');}}"# = some true := by kernel_rfl

end JsProof.Test262.RegExpUnicodeLoop.Controls

#print axioms JsProof.Test262.RegExpUnicodeLoop.Controls.chars_range
#print axioms JsProof.Test262.RegExpUnicodeLoop.Controls.chars_skip
#print axioms JsProof.Test262.RegExpUnicodeLoop.Controls.chars_adjacent
