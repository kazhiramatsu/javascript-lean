import Test262DateCopy
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateCopy.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := DateCopy.lexAll s | return false
  return (DateCopy.parse ts).isSome

theorem excluded_restricted : admitted r#"const arg = 42;
var original = new Date(arg);
original.toString = function() { throw
new Test262Error("text"); };
original.valueOf = function() { throw new Test262Error("value"); };
const clone = new Date(original);
assert.sameValue(clone.getTime(), arg);
"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"const Date = 42;
var original = new Date(Date);
original.toString = function() { throw new Test262Error("text"); };
original.valueOf = function() { throw new Test262Error("value"); };
const clone = new Date(original);
assert.sameValue(clone.getTime(), Date);
"# = false := by kernel_rfl
theorem excluded_prototype : admitted r#"const arg = 42;
var original = new Date(arg);
original.toString = function() { throw new Test262Error("text"); };
Date.prototype.valueOf = function() { throw new Test262Error("value"); };
const clone = new Date(original);
assert.sameValue(clone.getTime(), arg);
"# = false := by kernel_rfl
theorem excluded_wrong_receiver : admitted r#"const arg = 42;
var original = new Date(arg);
original.toString = function() { throw new Test262Error("text"); };
original.valueOf = function() { throw new Test262Error("value"); };
const clone = new Date(original);
assert.sameValue(original.getTime(), arg);
"# = false := by kernel_rfl
theorem excluded_reversed : admitted r#"const arg = 42;
var original = new Date(arg);
original.valueOf = function() { throw new Test262Error("text"); };
original.valueOf = function() { throw new Test262Error("value"); };
const clone = new Date(original);
assert.sameValue(clone.getTime(), arg);
"# = false := by kernel_rfl
theorem excluded_wrong_source : admitted r#"const arg = 42;
var original = new Date(arg);
original.toString = function() { throw new Test262Error("text"); };
original.valueOf = function() { throw new Test262Error("value"); };
const clone = new Date(arg);
assert.sameValue(clone.getTime(), arg);
"# = false := by kernel_rfl
theorem excluded_warning : admitted r#"const arg = 42;
var original = new Date(arg);
original.toString = function() { throw new TypeError("text"); };
original.valueOf = function() { throw new Test262Error("value"); };
const clone = new Date(original);
assert.sameValue(clone.getTime(), arg);
"# = false := by kernel_rfl

#print axioms JsProof.Test262.DateCopy.Boundary.excluded_restricted
#print axioms JsProof.Test262.DateCopy.Boundary.excluded_shadow
#print axioms JsProof.Test262.DateCopy.Boundary.excluded_prototype
#print axioms JsProof.Test262.DateCopy.Boundary.excluded_wrong_receiver
#print axioms JsProof.Test262.DateCopy.Boundary.excluded_reversed
#print axioms JsProof.Test262.DateCopy.Boundary.excluded_wrong_source
#print axioms JsProof.Test262.DateCopy.Boundary.excluded_warning

end JsProof.Test262.DateCopy.Boundary
