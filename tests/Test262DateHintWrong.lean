import Test262DateHint
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateHint.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := DateHint.lexAll s | none
  let c ← DateHint.parse ts
  return DateHint.check c

theorem unexpected_read : checked r#"var firstRuns = 0;
var secondRuns = 0;;
var scope = {
 valueOf: function(){ firstRuns += 1; return "late"; },
 get toString(){ secondRuns += 1; }
};
assert.sameValue(Date.prototype[Symbol.toPrimitive].call(scope, "number"), "late", "second method returns text");
assert.sameValue(firstRuns, 1, "value");
assert.sameValue(secondRuns, 1, "string");
"# = some false := by kernel_rfl
theorem wrong_throw : checked r#"var pair = {valueOf: null, toString: null};
assert.throws(RangeError,function(){Date.prototype[Symbol.toPrimitive].call(pair,"number");});
"# = some false := by kernel_rfl
theorem wrong_result : checked r#"var firstRuns = 0;
var secondRuns = 0;;
var scope = {
 valueOf: function(){ firstRuns += 1; return "late"; },
 toString: function(){ secondRuns += 1; return {}; }
};
assert.sameValue(Date.prototype[Symbol.toPrimitive].call(scope, "default"), "other", "second method returns text");
assert.sameValue(firstRuns, 1, "value");
assert.sameValue(secondRuns, 1, "string");
"# = some false := by kernel_rfl

#print axioms JsProof.Test262.DateHint.Wrong.unexpected_read
#print axioms JsProof.Test262.DateHint.Wrong.wrong_throw
#print axioms JsProof.Test262.DateHint.Wrong.wrong_result

end JsProof.Test262.DateHint.Wrong
