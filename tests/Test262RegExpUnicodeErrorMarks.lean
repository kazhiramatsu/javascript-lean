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

theorem marks_open : checked r#"assert.throws(SyntaxError,function(){RegExp("[","u");},"syntax");
assert.throws(SyntaxError,function(){RegExp("}","u");},"syntax");
assert.throws(SyntaxError,function(){RegExp("(","u");},"syntax");"# = some true := by kernel_rfl

theorem marks_range : checked r#"assert.throws(SyntaxError,function(){RegExp("[\\S-B]","u");},"syntax");
assert.throws(SyntaxError,function(){RegExp("[z-\\w]","u");},"syntax");
assert.throws(SyntaxError,function(){RegExp("[\\W-\\s]","u");},"syntax");"# = some true := by kernel_rfl

theorem marks_postfix : checked r#"assert.throws(SyntaxError,function(){RegExp("(?=.)??","u");},"syntax");
assert.throws(SyntaxError,function(){RegExp("(?!.){0,2}?","u");},"syntax");"# = some true := by kernel_rfl

theorem marks_quantifier : checked r#"assert.throws(SyntaxError,function(){RegExp("{23,}","u");},"syntax");
assert.throws(SyntaxError,function(){RegExp("*?","u");},"syntax");
assert.throws(SyntaxError,function(){RegExp("+","u");},"syntax");"# = some true := by kernel_rfl

theorem marks_incomplete : checked r#"assert.throws(SyntaxError,function(){RegExp("q{40,","u");},"syntax");
assert.throws(SyntaxError,function(){RegExp("x{","u");},"syntax");
assert.throws(SyntaxError,function(){RegExp("Z{1","u");},"syntax");"# = some true := by kernel_rfl

end JsProof.Test262.RegExpUnicodeError.Controls

#print axioms JsProof.Test262.RegExpUnicodeError.Controls.marks_open
#print axioms JsProof.Test262.RegExpUnicodeError.Controls.marks_range
#print axioms JsProof.Test262.RegExpUnicodeError.Controls.marks_postfix
#print axioms JsProof.Test262.RegExpUnicodeError.Controls.marks_quantifier
#print axioms JsProof.Test262.RegExpUnicodeError.Controls.marks_incomplete
