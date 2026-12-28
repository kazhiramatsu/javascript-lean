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

theorem wrong_count : checked r#"var rx=/./g; var hits=0; var saved; var box={}; var subject="a-b";
RegExp.prototype[Symbol.matchAll]=function(s){saved=s; hits++; return box;};
rx[Symbol.matchAll]=undefined;
assert.sameValue(subject.matchAll(rx),box);
assert.sameValue(saved,subject);
assert.sameValue(hits,0);"# = some false := by kernel_rfl

theorem wrong_twice : checked r#"var rx=/./g; var hits=0; var saved; var box={}; var subject="a-b";
RegExp.prototype[Symbol.matchAll]=function(s){saved=s; hits++; return box;};
rx[Symbol.matchAll]=null;
assert.sameValue(subject.matchAll(rx),box);
assert.sameValue(saved,subject);
assert.sameValue(hits,1);
rx[Symbol.matchAll]=undefined;
assert.sameValue(subject.matchAll(rx),box);
assert.sameValue(saved,subject);
assert.sameValue(hits,1);"# = some false := by kernel_rfl

theorem wrong_type : checked r#"assert.sameValue(typeof String.prototype.matchAll, "undefined");
delete RegExp.prototype[Symbol.matchAll];
var subject = "a-b";
assert.throws(TypeError, function(){ subject.matchAll(/./g); });"# = some false := by kernel_rfl

end JsProof.Test262.RegExpNewMatcher.Controls

#print axioms JsProof.Test262.RegExpNewMatcher.Controls.wrong_count
#print axioms JsProof.Test262.RegExpNewMatcher.Controls.wrong_twice
#print axioms JsProof.Test262.RegExpNewMatcher.Controls.wrong_type
