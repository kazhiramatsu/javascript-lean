import Test262DateCopy
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateCopy.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := DateCopy.lexAll s | none
  let c ← DateCopy.parse ts
  return DateCopy.check c

theorem preempt_methods : checked r#"const arg = 42;
var original = new Date(arg);
original.toString = function() { throw new Test262Error("text"); };
original.valueOf = function() { throw new Test262Error("value"); };
const clone = new Date(original);
assert.sameValue(clone.getTime(), arg);
"# = some true := by kernel_rfl
theorem invalid_slot : checked r#"const arg = NaN;
var original = new Date(arg);
original.toString = function() { throw new Test262Error("text"); };
original.valueOf = function() { throw new Test262Error("value"); };
const clone = new Date(original);
assert.sameValue(clone.getTime(), arg);
"# = some true := by kernel_rfl

#print axioms JsProof.Test262.DateCopy.Ordinary.preempt_methods
#print axioms JsProof.Test262.DateCopy.Ordinary.invalid_slot

end JsProof.Test262.DateCopy.Ordinary
