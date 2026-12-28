import Test262RegExpUnicodeLoop
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpUnicodeLoop.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_return_line : accepted "function letter(t){ return\n('A'<=t&&t<='Z')||('a'<=t&&t<='z'); }\nfor(var n=0x40;n<=0x43;++n){var s=String.fromCharCode(n);if(!letter(s)){assert.throws(SyntaxError,function(){RegExp(\"\\\\c\"+s,'u');},'found '+s+'!');}}" = false := by kernel_rfl

theorem excluded_case_return : accepted "function mark(t){switch(t){ case '.': case '/': return /*\r\n*/ true; default: return false; }}\nfor(var n=44;n<=47;++n){var s=String.fromCharCode(n);if(!mark(s)){assert.throws(SyntaxError,function(){RegExp(\"\\\\\"+s,'u');},'found '+s+'!');}}" = false := by kernel_rfl

theorem excluded_index : accepted "function letter(t){ return ('A'<=t&&t<='Z')||('a'<=t&&t<='z'); }\nfor(var n=0x40;n<=0x43;++n2){var s=String.fromCharCode(n);if(!letter(s)){assert.throws(SyntaxError,function(){RegExp(\"\\\\c\"+s,'u');},'found '+s+'!');}}" = false := by kernel_rfl

theorem excluded_different : accepted "function letter(t){ return ('A'<=t&&t<='Z')||('a'<=t&&t<='z'); }\nfor(var n=0x40;n<=0x43;++n){var s=String.fromCharCode(n);if(!letter(t)){assert.throws(SyntaxError,function(){RegExp(\"\\\\c\"+s,'u');},'found '+s+'!');}}" = false := by kernel_rfl

theorem excluded_collision : accepted "function letter(t){ return ('A'<=t&&t<='Z')||('a'<=t&&t<='z'); }\nfor(var n=0x40;n<=0x43;++n){var n=String.fromCharCode(n);if(!letter(s)){assert.throws(SyntaxError,function(){RegExp(\"\\\\c\"+s,'u');},'found '+s+'!');}}" = false := by kernel_rfl

theorem excluded_name : accepted "function letter(t){ return ('A'<=t&&t<='Z')||('a'<=t&&t<='z'); }\nfor(var RegExp=0x40;n<=0x43;++n){var s=String.fromCharCode(n);if(!letter(s)){assert.throws(SyntaxError,function(){RegExp(\"\\\\c\"+s,'u');},'found '+s+'!');}}" = false := by kernel_rfl

theorem excluded_constructor : accepted "function letter(t){ return ('A'<=t&&t<='Z')||('a'<=t&&t<='z'); }\nfor(var n=0x40;n<=0x43;++n){var s=Other.fromCharCode(n);if(!letter(s)){assert.throws(SyntaxError,function(){RegExp(\"\\\\c\"+s,'u');},'found '+s+'!');}}" = false := by kernel_rfl

theorem excluded_bracket : accepted "function mark(t){switch(t){ case '.': break; case '/': return true; default: return false; }}\nfor(var n=44;n<=47;++n){var s=String.fromCharCode(n);if(!mark(s)){assert.throws(SyntaxError,function(){RegExp(\"\\\\\"+s,'u');},'found '+s+'!');}}" = false := by kernel_rfl

theorem excluded_message : accepted "function letter(t){ return ('A'<=t&&t<='Z')||('a'<=t&&t<='z'); }\nfor(var n=0x40;n<=0x43;++n){var s=String.fromCharCode(n);if(!letter(s)){assert.throws(SyntaxError,function(){RegExp(\"\\\\c\"+s,'u');},'found '+f()+'!');}}" = false := by kernel_rfl

theorem excluded_bound : accepted "function letter(t){ return ('A'<=t&&t<='Z')||('a'<=t&&t<='z'); }\nfor(var n=0x40;n<=128;++n){var s=String.fromCharCode(n);if(!letter(s)){assert.throws(SyntaxError,function(){RegExp(\"\\\\c\"+s,'u');},'found '+s+'!');}}" = false := by kernel_rfl

theorem excluded_shadow : accepted "function letter(t){ return ('A'<=t&&t<='Z')||('a'<=t&&t<='z'); }\nfor(var n=0x40;n<=0x43;++n){var s=String.fromCharCode(n);if(!letter(s)){assert.throws(SyntaxError,function(RegExp){RegExp(\"\\\\c\"+s,'u');},'found '+s+'!');}}" = false := by kernel_rfl

theorem excluded_unknown : accepted "function letter(t){ return ('A'<=t&&t<='Z')||('a'<=t&&t<='z'); }\nfor(var n=0x40;n<=0x43;++n){var s=String.fromCharCode(n);if(!magic(s)){assert.throws(SyntaxError,function(){RegExp(\"\\\\c\"+s,'u');},'found '+s+'!');}}" = false := by kernel_rfl

theorem excluded_tail : accepted "function mark(t){switch(t){ case '.': case '/': return true; default: return false; }}\nfor(var n=44;n<=47;++n){var s=String.fromCharCode(n);if(!mark(s)){assert.throws(SyntaxError,function(){RegExp(\"\\\\\"+s,'u');},'found '+s+'!');}}another();" = false := by kernel_rfl

end JsProof.Test262.RegExpUnicodeLoop.Boundary

#print axioms JsProof.Test262.RegExpUnicodeLoop.Boundary.excluded_return_line
#print axioms JsProof.Test262.RegExpUnicodeLoop.Boundary.excluded_case_return
#print axioms JsProof.Test262.RegExpUnicodeLoop.Boundary.excluded_index
#print axioms JsProof.Test262.RegExpUnicodeLoop.Boundary.excluded_different
#print axioms JsProof.Test262.RegExpUnicodeLoop.Boundary.excluded_collision
#print axioms JsProof.Test262.RegExpUnicodeLoop.Boundary.excluded_name
#print axioms JsProof.Test262.RegExpUnicodeLoop.Boundary.excluded_constructor
#print axioms JsProof.Test262.RegExpUnicodeLoop.Boundary.excluded_bracket
#print axioms JsProof.Test262.RegExpUnicodeLoop.Boundary.excluded_message
#print axioms JsProof.Test262.RegExpUnicodeLoop.Boundary.excluded_bound
#print axioms JsProof.Test262.RegExpUnicodeLoop.Boundary.excluded_shadow
#print axioms JsProof.Test262.RegExpUnicodeLoop.Boundary.excluded_unknown
#print axioms JsProof.Test262.RegExpUnicodeLoop.Boundary.excluded_tail
