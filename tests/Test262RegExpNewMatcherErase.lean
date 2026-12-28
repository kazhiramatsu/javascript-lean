import Test262RegExpNewMatcher
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpNewMatcher.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem erase_word : checked r#"assert.sameValue(typeof String.prototype.matchAll, "function");
delete RegExp.prototype[Symbol.matchAll];
var subject = "a-b";
assert.throws(TypeError, function(){ subject.matchAll(/\w/g); });"# = some true := by kernel_rfl

theorem erase_dot : checked r#"assert.sameValue(typeof String.prototype.matchAll, "function");
delete RegExp.prototype[Symbol.matchAll];
var subject = "";
assert.throws(TypeError, function(){ subject.matchAll(/./g); });"# = some true := by kernel_rfl

end JsProof.Test262.RegExpNewMatcher.Controls

#print axioms JsProof.Test262.RegExpNewMatcher.Controls.erase_word
#print axioms JsProof.Test262.RegExpNewMatcher.Controls.erase_dot
