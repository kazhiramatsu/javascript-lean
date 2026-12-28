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

theorem table_mark : checked r#"function mark(t){switch(t){ case '.': case '/': return true; default: return false; }}
for(var n=44;n<=47;++n){var s=String.fromCharCode(n);if(!mark(s)){assert.throws(SyntaxError,function(){RegExp("\\"+s,'u');},'found '+s+'!');}}"# = some true := by kernel_rfl

theorem table_sequence : checked r#"function mark(t){switch(t){ case '.': case '/': return true; default: return false; }}
for(var n=44;n<=46;++n){var s=String.fromCharCode(n);if(!mark(s)&&s!=="-"){assert.throws(SyntaxError,function(){RegExp("[\\"+s+"]",'u');},'found '+s+'!');}}
for(var n=45;n<=47;++n){var s=String.fromCharCode(n);if(!mark(s)){assert.throws(SyntaxError,function(){RegExp("\\"+s,'u');},'found '+s+'!');}}"# = some true := by kernel_rfl

theorem table_number : checked r#"function zero(t){switch(t){case '0':return true;default:return false;}}
for(var n=48;n<=50;++n){var s=String.fromCharCode(n);if(!zero(s)){assert.throws(SyntaxError,function(){RegExp("[\\"+s+"]",'u');},'found '+s+'!');}}"# = some true := by kernel_rfl

theorem table_both : checked r#"function letter(t){ return ('A'<=t&&t<='Z')||('a'<=t&&t<='z'); }
function mark(t){switch(t){ case '.': case '/': return true; default: return false; }}
for(var n=44;n<=47;++n){var s=String.fromCharCode(n);if(!letter(s)&&!mark(s)&&s!=='-'){assert.throws(SyntaxError,function(){RegExp("[\\"+s+"]",'u');},'found '+s+'!');}}"# = some true := by kernel_rfl

end JsProof.Test262.RegExpUnicodeLoop.Controls

#print axioms JsProof.Test262.RegExpUnicodeLoop.Controls.table_mark
#print axioms JsProof.Test262.RegExpUnicodeLoop.Controls.table_sequence
#print axioms JsProof.Test262.RegExpUnicodeLoop.Controls.table_number
#print axioms JsProof.Test262.RegExpUnicodeLoop.Controls.table_both
