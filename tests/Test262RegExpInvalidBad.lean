import Test262RegExpInvalid
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpInvalid.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem bad_adjacent : checked r#"assert.throws(SyntaxError,function(){ var sample = new RegExp("[a-z-b]"); });"# = some false := by kernel_rfl

theorem bad_overlap : checked r#"assert.throws(SyntaxError,function(){ var sample = new RegExp("[m-qc-e]"); });"# = some false := by kernel_rfl

theorem bad_equal : checked r#"assert.throws(SyntaxError,function(){ var sample = new RegExp("[e-e]"); });"# = some false := by kernel_rfl

theorem bad_literal : checked r#"assert.throws(SyntaxError,function(){ var sample = new RegExp("[z\\-a]"); });"# = some false := by kernel_rfl

theorem bad_lazy : checked r#"assert.throws(SyntaxError,function(){ var sample = new RegExp("k??"); });"# = some false := by kernel_rfl

theorem bad_plus : checked r#"try { throw new Test262Error("unexpected "+(new RegExp("a+?"))); } catch(issue) {assert.sameValue(issue instanceof SyntaxError,true,"syntax");}"# = some false := by kernel_rfl

theorem bad_optional : checked r#"assert.throws(SyntaxError,function(){ var sample = new RegExp("a{2,4}?"); });"# = some false := by kernel_rfl

theorem bad_escape : checked r#"assert.throws(SyntaxError,function(){ var sample = new RegExp("\\\\"); });"# = some false := by kernel_rfl

theorem bad_supported : checked r#"assert.throws(SyntaxError,function(){ var sample = new RegExp("","dgimsuy"); });"# = some false := by kernel_rfl

end JsProof.Test262.RegExpInvalid.Controls

#print axioms JsProof.Test262.RegExpInvalid.Controls.bad_adjacent
#print axioms JsProof.Test262.RegExpInvalid.Controls.bad_overlap
#print axioms JsProof.Test262.RegExpInvalid.Controls.bad_equal
#print axioms JsProof.Test262.RegExpInvalid.Controls.bad_literal
#print axioms JsProof.Test262.RegExpInvalid.Controls.bad_lazy
#print axioms JsProof.Test262.RegExpInvalid.Controls.bad_plus
#print axioms JsProof.Test262.RegExpInvalid.Controls.bad_optional
#print axioms JsProof.Test262.RegExpInvalid.Controls.bad_escape
#print axioms JsProof.Test262.RegExpInvalid.Controls.bad_supported
