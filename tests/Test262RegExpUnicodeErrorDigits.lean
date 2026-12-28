import Test262RegExpUnicodeError
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpUnicodeError.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem digits_hex : checked r#"assert.throws(SyntaxError,function(){RegExp("\\xA","u");},"syntax");
assert.throws(SyntaxError,function(){RegExp("[\\x]","u");},"syntax");"# = some true := by kernel_rfl

theorem digits_unicode : checked r#"assert.throws(SyntaxError,function(){RegExp("\\uB1","u");},"syntax");
assert.throws(SyntaxError,function(){RegExp("[\\u000]","u");},"syntax");
assert.throws(SyntaxError,function(){RegExp("\\u{1A","u");},"syntax");
assert.throws(SyntaxError,function(){RegExp("[\\u{}]","u");},"syntax");"# = some true := by kernel_rfl

theorem digits_zero : checked r#"assert.throws(SyntaxError,function(){RegExp("\\06","u");},"syntax");
assert.throws(SyntaxError,function(){RegExp("[\\00]","u");},"syntax");
assert.throws(SyntaxError,function(){RegExp("\\1","u");},"syntax");
assert.throws(SyntaxError,function(){RegExp("[\\9]","u");},"syntax");"# = some true := by kernel_rfl

theorem digits_control : checked r#"assert.throws(SyntaxError,function(){RegExp("\\c%","u");},"syntax");
assert.throws(SyntaxError,function(){RegExp("[\\c!]","u");},"syntax");"# = some true := by kernel_rfl

theorem digits_class : checked r#"assert.throws(SyntaxError,function(){RegExp("[\\B]","u");},"syntax");
assert.throws(SyntaxError,function(){RegExp("\\-","u");},"syntax");
assert.throws(SyntaxError,function(){RegExp("[\\M]","u");},"syntax");"# = some true := by kernel_rfl

end JsProof.Test262.RegExpUnicodeError.Controls

#print axioms JsProof.Test262.RegExpUnicodeError.Controls.digits_hex
#print axioms JsProof.Test262.RegExpUnicodeError.Controls.digits_unicode
#print axioms JsProof.Test262.RegExpUnicodeError.Controls.digits_zero
#print axioms JsProof.Test262.RegExpUnicodeError.Controls.digits_control
#print axioms JsProof.Test262.RegExpUnicodeError.Controls.digits_class
