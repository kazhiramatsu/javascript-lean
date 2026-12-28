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

theorem bad_paired : checked r#"assert.throws(SyntaxError,function(){RegExp("()","u");},"syntax");"# = some false := by kernel_rfl

theorem bad_quantifier : checked r#"assert.throws(SyntaxError,function(){RegExp("a{2,3}","u");},"syntax");"# = some false := by kernel_rfl

theorem bad_hex : checked r#"assert.throws(SyntaxError,function(){RegExp("\\xA1","u");},"syntax");"# = some false := by kernel_rfl

theorem bad_unicode : checked r#"assert.throws(SyntaxError,function(){RegExp("\\u{1}","u");},"syntax");"# = some false := by kernel_rfl

theorem bad_single : checked r#"assert.throws(SyntaxError,function(){RegExp("\\0","u");},"syntax");"# = some false := by kernel_rfl

theorem bad_class : checked r#"assert.throws(SyntaxError,function(){RegExp("[\\-]","u");},"syntax");"# = some false := by kernel_rfl

theorem bad_bound : checked r#"assert.throws(SyntaxError,function(){RegExp("\\B","u");},"syntax");"# = some false := by kernel_rfl

theorem bad_reference : checked r#"assert.throws(SyntaxError,function(){RegExp("(a)\\1","u");},"syntax");"# = some false := by kernel_rfl

theorem bad_late : checked r#"assert.throws(SyntaxError,function(){RegExp("x{","u");},"syntax");
assert.throws(SyntaxError,function(){RegExp("[a-z]","u");},"syntax");"# = some false := by kernel_rfl

end JsProof.Test262.RegExpUnicodeError.Controls

#print axioms JsProof.Test262.RegExpUnicodeError.Controls.bad_paired
#print axioms JsProof.Test262.RegExpUnicodeError.Controls.bad_quantifier
#print axioms JsProof.Test262.RegExpUnicodeError.Controls.bad_hex
#print axioms JsProof.Test262.RegExpUnicodeError.Controls.bad_unicode
#print axioms JsProof.Test262.RegExpUnicodeError.Controls.bad_single
#print axioms JsProof.Test262.RegExpUnicodeError.Controls.bad_class
#print axioms JsProof.Test262.RegExpUnicodeError.Controls.bad_bound
#print axioms JsProof.Test262.RegExpUnicodeError.Controls.bad_reference
#print axioms JsProof.Test262.RegExpUnicodeError.Controls.bad_late
