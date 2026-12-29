import Test262DateHint
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateHint.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := DateHint.lexAll s | none
  let c ← DateHint.parse ts
  return DateHint.check c

theorem fallback : checked r#"var firstRuns = 0;
var secondRuns = 0;;
var scope = {
 valueOf: function(){ firstRuns += 1; return "late"; },
 toString: function(){ secondRuns += 1; return {}; }
};
assert.sameValue(Date.prototype[Symbol.toPrimitive].call(scope, "default"), "late", "second method returns text");
assert.sameValue(firstRuns, 1, "value");
assert.sameValue(secondRuns, 1, "string");
"# = some true := by kernel_rfl
theorem no_access : checked r#"var firstRuns = 0;
var secondRuns = 0;;
var scope = {
 valueOf: function(){ firstRuns += 1; return "late"; },
 get toString(){ secondRuns += 1; }
};
assert.sameValue(Date.prototype[Symbol.toPrimitive].call(scope, "number"), "late", "second method returns text");
assert.sameValue(firstRuns, 1, "value");
assert.sameValue(secondRuns, 0, "string");
"# = some true := by kernel_rfl
theorem read_then_call : checked r#"var firstRuns = 0;
var secondRuns = 0;;
var scope = {
 valueOf: function(){ firstRuns += 1; return "late"; },
 get toString(){ secondRuns += 1; }
};
assert.sameValue(Date.prototype[Symbol.toPrimitive].call(scope, "string"), "late", "second method returns text");
assert.sameValue(firstRuns, 1, "value");
assert.sameValue(secondRuns, 1, "string");
"# = some true := by kernel_rfl
theorem unsupported_pair : checked r#"var pair = {valueOf: null, toString: null};
assert.throws(TypeError,function(){Date.prototype[Symbol.toPrimitive].call(pair,"number");});
"# = some true := by kernel_rfl

#print axioms JsProof.Test262.DateHint.Ordinary.fallback
#print axioms JsProof.Test262.DateHint.Ordinary.no_access
#print axioms JsProof.Test262.DateHint.Ordinary.read_then_call
#print axioms JsProof.Test262.DateHint.Ordinary.unsupported_pair

end JsProof.Test262.DateHint.Ordinary
