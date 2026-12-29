import Test262DateSubclass
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateSubclass.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := DateSubclass.lexAll s | none
  let c ← DateSubclass.parse ts
  return DateSubclass.check c

theorem called : checked r#"var entries = 0;
var Host = function() { entries += 1; };
var sample;
sample = Reflect.construct(Date, [8], Host);
assert.sameValue(Object.getPrototypeOf(sample), Host.prototype);
assert.sameValue(entries, 0, "untouched");
assert.sameValue(Date.prototype.getTime.call(sample), 8);
Host.prototype = null;
sample = Reflect.construct(Date, [31], Host);
assert.sameValue(Object.getPrototypeOf(sample), Date.prototype);
assert.sameValue(entries, 1);
assert.sameValue(sample.getTime(), 31);
"# = some false := by kernel_rfl
theorem swapped : checked r#"var entries = 0;
var Host = function() { entries += 1; };
var sample;
sample = Reflect.construct(Date, [8], Host);
assert.sameValue(Object.getPrototypeOf(sample), Date.prototype);
assert.sameValue(entries, 0, "untouched");
assert.sameValue(Date.prototype.getTime.call(sample), 8);
Host.prototype = null;
sample = Reflect.construct(Date, [31], Host);
assert.sameValue(Object.getPrototypeOf(sample), Date.prototype);
assert.sameValue(entries, 0);
assert.sameValue(sample.getTime(), 31);
"# = some false := by kernel_rfl
theorem stale : checked r#"var entries = 0;
var Host = function() { entries += 1; };
var sample;
sample = Reflect.construct(Date, [8], Host);
assert.sameValue(Object.getPrototypeOf(sample), Host.prototype);
assert.sameValue(entries, 0, "untouched");
assert.sameValue(Date.prototype.getTime.call(sample), 8);
Host.prototype = null;
sample = Reflect.construct(Date, [31], Host);
assert.sameValue(Object.getPrototypeOf(sample), Date.prototype);
assert.sameValue(entries, 0);
assert.sameValue(sample.getTime(), 8);
"# = some false := by kernel_rfl
theorem fallback : checked r#"var entries = 0;
var Host = function() { entries += 1; };
var sample;
sample = Reflect.construct(Date, [8], Host);
assert.sameValue(Object.getPrototypeOf(sample), Host.prototype);
assert.sameValue(entries, 0, "untouched");
assert.sameValue(Date.prototype.getTime.call(sample), 8);
Host.prototype = null;
sample = Reflect.construct(Date, [31], Host);
assert.sameValue(Object.getPrototypeOf(sample), Host.prototype);
assert.sameValue(entries, 0);
assert.sameValue(sample.getTime(), 31);
"# = some false := by kernel_rfl

#print axioms JsProof.Test262.DateSubclass.Wrong.called
#print axioms JsProof.Test262.DateSubclass.Wrong.swapped
#print axioms JsProof.Test262.DateSubclass.Wrong.stale
#print axioms JsProof.Test262.DateSubclass.Wrong.fallback

end JsProof.Test262.DateSubclass.Wrong
