import Test262DateSubclass
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateSubclass.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := DateSubclass.lexAll s | return false
  return (DateSubclass.parse ts).isSome

theorem excluded_alias : admitted r#"var entries = 0;
var sample = function() { entries += 1; };
var sample;
sample = Reflect.construct(Date, [8], sample);
assert.sameValue(Object.getPrototypeOf(sample), sample.prototype);
assert.sameValue(entries, 0, "untouched");
assert.sameValue(Date.prototype.getTime.call(sample), 8);
sample.prototype = null;
sample = Reflect.construct(Date, [31], sample);
assert.sameValue(Object.getPrototypeOf(sample), Date.prototype);
assert.sameValue(entries, 0);
assert.sameValue(sample.getTime(), 31);
"# = false := by kernel_rfl
theorem excluded_getter : admitted r#"var entries = 0;
var Host = function() { entries += 1; };
var sample;
sample = Reflect.construct(Date, [8], Host);
assert.sameValue(Object.getPrototypeOf(sample), Host.prototype);
assert.sameValue(entries, 0, "untouched");
assert.sameValue(Date.prototype.getTime.call(sample), 8);
Host.prototype = {};
sample = Reflect.construct(Date, [31], Host);
assert.sameValue(Object.getPrototypeOf(sample), Date.prototype);
assert.sameValue(entries, 0);
assert.sameValue(sample.getTime(), 31);
"# = false := by kernel_rfl
theorem excluded_arity : admitted r#"var entries = 0;
var Host = function() { entries += 1; };
var sample;
sample = Reflect.construct(Date, [8, 9], Host);
assert.sameValue(Object.getPrototypeOf(sample), Host.prototype);
assert.sameValue(entries, 0, "untouched");
assert.sameValue(Date.prototype.getTime.call(sample), 8);
Host.prototype = null;
sample = Reflect.construct(Date, [31], Host);
assert.sameValue(Object.getPrototypeOf(sample), Date.prototype);
assert.sameValue(entries, 0);
assert.sameValue(sample.getTime(), 31);
"# = false := by kernel_rfl
theorem excluded_direct : admitted r#"var entries = 0;
var Host = function() { entries += 1; };
var sample;
sample = Reflect.construct(Date, [8], Host);
assert.sameValue(Object.getPrototypeOf(sample), Host.prototype);
assert.sameValue(entries, 0, "untouched");
assert.sameValue(sample.getTime(), 8);
Host.prototype = null;
sample = Reflect.construct(Date, [31], Host);
assert.sameValue(Object.getPrototypeOf(sample), Date.prototype);
assert.sameValue(entries, 0);
assert.sameValue(sample.getTime(), 31);
"# = false := by kernel_rfl
theorem excluded_target : admitted r#"var entries = 0;
var Host = function() { entries += 1; };
var sample;
sample = Reflect.construct(Date, [8], Host);
assert.sameValue(Object.getPrototypeOf(sample), Host.prototype);
assert.sameValue(entries, 0, "untouched");
assert.sameValue(Date.prototype.getTime.call(sample), 8);
Host.prototype = null;
sample = Reflect.construct(Date, [31], Date);
assert.sameValue(Object.getPrototypeOf(sample), Date.prototype);
assert.sameValue(entries, 0);
assert.sameValue(sample.getTime(), 31);
"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"var entries = 0;
var Host = function() { entries += 1; };
var Reflect;
Reflect = Reflect.construct(Date, [8], Host);
assert.sameValue(Object.getPrototypeOf(Reflect), Host.prototype);
assert.sameValue(entries, 0, "untouched");
assert.sameValue(Date.prototype.getTime.call(Reflect), 8);
Host.prototype = null;
Reflect = Reflect.construct(Date, [31], Host);
assert.sameValue(Object.getPrototypeOf(Reflect), Date.prototype);
assert.sameValue(entries, 0);
assert.sameValue(Reflect.getTime(), 31);
"# = false := by kernel_rfl

#print axioms JsProof.Test262.DateSubclass.Boundary.excluded_alias
#print axioms JsProof.Test262.DateSubclass.Boundary.excluded_getter
#print axioms JsProof.Test262.DateSubclass.Boundary.excluded_arity
#print axioms JsProof.Test262.DateSubclass.Boundary.excluded_direct
#print axioms JsProof.Test262.DateSubclass.Boundary.excluded_target
#print axioms JsProof.Test262.DateSubclass.Boundary.excluded_shadow

end JsProof.Test262.DateSubclass.Boundary
