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

theorem bad_form : checked r#"function mark(t){switch(t){ case '.': case '/': return true; default: return false; }}
for(var n=44;n<=47;++n){var s=String.fromCharCode(n);if(!mark(s)){assert.throws(SyntaxError,function(){RegExp("[\\"+s+"]",'u');},'found '+s+'!');}}"# = some false := by kernel_rfl

theorem bad_letter : checked r#"function letter(t){ return ('B'<=t&&t<='Z')||('a'<=t&&t<='z'); }
for(var n=64;n<=65;++n){var s=String.fromCharCode(n);if(!letter(s)){assert.throws(SyntaxError,function(){RegExp("\\c"+s,'u');},'found '+s+'!');}}"# = some false := by kernel_rfl

theorem bad_zero : checked r#"function zero(t){switch(t){case '1':return true;default:return false;}}
for(var n=48;n<=49;++n){var s=String.fromCharCode(n);if(!zero(s)){assert.throws(SyntaxError,function(){RegExp("\\"+s,'u');},'found '+s+'!');}}"# = some false := by kernel_rfl

theorem bad_class : checked r#"for(var n=66;n<=66;++n){var s=String.fromCharCode(n);if(s!=='x'){assert.throws(SyntaxError,function(){RegExp("\\"+s,'u');},'found '+s+'!');}}"# = some false := by kernel_rfl

theorem bad_late : checked r#"for(var n=44;n<=46;++n){var s=String.fromCharCode(n);if(s!=='-'){assert.throws(SyntaxError,function(){RegExp("\\"+s,'u');},'found '+s+'!');}}"# = some false := by kernel_rfl

end JsProof.Test262.RegExpUnicodeLoop.Controls

#print axioms JsProof.Test262.RegExpUnicodeLoop.Controls.bad_form
#print axioms JsProof.Test262.RegExpUnicodeLoop.Controls.bad_letter
#print axioms JsProof.Test262.RegExpUnicodeLoop.Controls.bad_zero
#print axioms JsProof.Test262.RegExpUnicodeLoop.Controls.bad_class
#print axioms JsProof.Test262.RegExpUnicodeLoop.Controls.bad_late
