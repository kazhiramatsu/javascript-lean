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

theorem quantifiers_start : checked r#"assert.throws(SyntaxError,function(){ var sample = new RegExp("{2,4}z"); });"# = some true := by kernel_rfl

theorem quantifiers_join : checked r#"try { throw new Test262Error("unexpected "+(new RegExp("x**"))); } catch(issue) {assert.sameValue(issue instanceof SyntaxError,true,"syntax");}"# = some true := by kernel_rfl

theorem quantifiers_suffix : checked r#"try { throw new Test262Error("unexpected "+(new RegExp("a??+"))); } catch(issue) {assert.sameValue(issue instanceof SyntaxError,true,"syntax");}"# = some true := by kernel_rfl

theorem quantifiers_inverted : checked r#"assert.throws(SyntaxError,function(){ var sample = new RegExp("a{4,2}","i"); });"# = some true := by kernel_rfl

theorem quantifiers_second : checked r#"try { throw new Test262Error("unexpected "+(new RegExp("b{2,}?{1}"))); } catch(issue) {assert.sameValue(issue instanceof SyntaxError,true,"syntax");}"# = some true := by kernel_rfl

theorem quantifiers_word : checked r#"assert.throws(SyntaxError,function(){ var sample = new RegExp("\\\\a\\"); });"# = some true := by kernel_rfl

theorem quantifiers_repeat : checked r#"assert.throws(SyntaxError,function(){ var sample = new RegExp("","gg"); });"# = some true := by kernel_rfl

theorem quantifiers_unicode : checked r#"assert.throws(SyntaxError,function(){ var sample = new RegExp("x","vu"); });"# = some true := by kernel_rfl

theorem quantifiers_unknown : checked r#"assert.throws(SyntaxError,function(){ var sample = new RegExp("a","gq"); });"# = some true := by kernel_rfl

end JsProof.Test262.RegExpInvalid.Controls

#print axioms JsProof.Test262.RegExpInvalid.Controls.quantifiers_start
#print axioms JsProof.Test262.RegExpInvalid.Controls.quantifiers_join
#print axioms JsProof.Test262.RegExpInvalid.Controls.quantifiers_suffix
#print axioms JsProof.Test262.RegExpInvalid.Controls.quantifiers_inverted
#print axioms JsProof.Test262.RegExpInvalid.Controls.quantifiers_second
#print axioms JsProof.Test262.RegExpInvalid.Controls.quantifiers_word
#print axioms JsProof.Test262.RegExpInvalid.Controls.quantifiers_repeat
#print axioms JsProof.Test262.RegExpInvalid.Controls.quantifiers_unicode
#print axioms JsProof.Test262.RegExpInvalid.Controls.quantifiers_unknown
