import Test262DateHint
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateHint.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := DateHint.lexAll s | return false
  return (DateHint.parse ts).isSome

theorem excluded_line : admitted r#"var firstRuns = 0;
var secondRuns = 0;;
var scope = {
 valueOf: function(){ firstRuns += 1; return
"late"; },
 toString: function(){ secondRuns += 1; return {}; }
};
assert.sameValue(Date.prototype[Symbol.toPrimitive].call(scope, "default"), "late", "second method returns text");
assert.sameValue(firstRuns, 1, "value");
assert.sameValue(secondRuns, 1, "string");
"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"var Date = 0;
var secondRuns = 0;;
var scope = {
 valueOf: function(){ Date += 1; return "late"; },
 toString: function(){ secondRuns += 1; return {}; }
};
assert.sameValue(Date.prototype[Symbol.toPrimitive].call(scope, "default"), "late", "second method returns text");
assert.sameValue(Date, 1, "value");
assert.sameValue(secondRuns, 1, "string");
"# = false := by kernel_rfl
theorem excluded_unknown : admitted r#"var firstRuns = 0;
var secondRuns = 0;;
var scope = {
 valueOf: function(){ firstRuns += 1; return "late"; },
 toString: function(){ other += 1; return {}; }
};
assert.sameValue(Date.prototype[Symbol.toPrimitive].call(scope, "default"), "late", "second method returns text");
assert.sameValue(firstRuns, 1, "value");
assert.sameValue(secondRuns, 1, "string");
"# = false := by kernel_rfl
theorem excluded_duplicate : admitted r#"var secondRuns = 0;
var secondRuns = 0;;
var scope = {
 valueOf: function(){ firstRuns += 1; return "late"; },
 toString: function(){ secondRuns += 1; return {}; }
};
assert.sameValue(Date.prototype[Symbol.toPrimitive].call(scope, "default"), "late", "second method returns text");
assert.sameValue(firstRuns, 1, "value");
assert.sameValue(secondRuns, 1, "string");
"# = false := by kernel_rfl
theorem excluded_unrelated : admitted r#"var firstRuns = 0;
var secondRuns = 0;;
var scope = {
 valueOf: function(){ firstRuns += 1; return "late"; },
 toString: function(){ secondRuns += 1; return {}; }
};
assert.sameValue(Date.prototype[Symbol.toStringTag].call(scope, "default"), "late", "second method returns text");
assert.sameValue(firstRuns, 1, "value");
assert.sameValue(secondRuns, 1, "string");
"# = false := by kernel_rfl
theorem excluded_new_input : admitted r#"var firstRuns = 0;
var secondRuns = 0;;
var scope = {
 valueOf: function(){ firstRuns += 1; return "late"; },
 get toString(){ secondRuns += 1; }
};
assert.sameValue(Date.prototype[Symbol.toPrimitive].call({}, "number"), "late", "second method returns text");
assert.sameValue(firstRuns, 1, "value");
assert.sameValue(secondRuns, 0, "string");
"# = false := by kernel_rfl

#print axioms JsProof.Test262.DateHint.Boundary.excluded_line
#print axioms JsProof.Test262.DateHint.Boundary.excluded_shadow
#print axioms JsProof.Test262.DateHint.Boundary.excluded_unknown
#print axioms JsProof.Test262.DateHint.Boundary.excluded_duplicate
#print axioms JsProof.Test262.DateHint.Boundary.excluded_unrelated
#print axioms JsProof.Test262.DateHint.Boundary.excluded_new_input

end JsProof.Test262.DateHint.Boundary
