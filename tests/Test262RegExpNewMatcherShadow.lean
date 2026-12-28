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

theorem shadow_null : checked r#"var rx=/./g; var hits=0; var saved; var box={}; var subject="a-b";
RegExp.prototype[Symbol.matchAll]=function(s){saved=s; hits++; return box;};
rx[Symbol.matchAll]=null;
assert.sameValue(subject.matchAll(rx),box);
assert.sameValue(saved,subject);
assert.sameValue(hits,1);"# = some true := by kernel_rfl

theorem shadow_undef : checked r#"var rx=/\w/g; var hits=0; var saved; var box={}; var subject="";
RegExp.prototype[Symbol.matchAll]=function(s){saved=s; hits++; return box;};
rx[Symbol.matchAll]=undefined;
assert.sameValue(subject.matchAll(rx),box);
assert.sameValue(saved,subject);
assert.sameValue(hits,1);"# = some true := by kernel_rfl

theorem shadow_twice : checked r#"var rx=/./g; var hits=0; var saved; var box={}; var subject="a-b";
RegExp.prototype[Symbol.matchAll]=function(s){saved=s; hits++; return box;};
rx[Symbol.matchAll]=null;
assert.sameValue(subject.matchAll(rx),box);
assert.sameValue(saved,subject);
assert.sameValue(hits,1);
rx[Symbol.matchAll]=undefined;
assert.sameValue(subject.matchAll(rx),box);
assert.sameValue(saved,subject);
assert.sameValue(hits,2);"# = some true := by kernel_rfl

theorem shadow_reuse : checked r#"var rx=/./g; var hits=0; var saved; var box={}; var subject="a-b";
RegExp.prototype[Symbol.matchAll]=function(s){saved=s; hits++; return box;};
rx[Symbol.matchAll]=undefined;
assert.sameValue(subject.matchAll(rx),box);
assert.sameValue(saved,subject);
assert.sameValue(hits,1);
rx[Symbol.matchAll]=undefined;
assert.sameValue(subject.matchAll(rx),box);
assert.sameValue(saved,subject);
assert.sameValue(hits,2);
rx[Symbol.matchAll]=null;
assert.sameValue(subject.matchAll(rx),box);
assert.sameValue(saved,subject);
assert.sameValue(hits,3);"# = some true := by kernel_rfl

end JsProof.Test262.RegExpNewMatcher.Controls

#print axioms JsProof.Test262.RegExpNewMatcher.Controls.shadow_null
#print axioms JsProof.Test262.RegExpNewMatcher.Controls.shadow_undef
#print axioms JsProof.Test262.RegExpNewMatcher.Controls.shadow_twice
#print axioms JsProof.Test262.RegExpNewMatcher.Controls.shadow_reuse
