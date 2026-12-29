import Test262DateArgumentBypass
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateArgumentBypass.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := DateArgumentBypass.lexAll s | return false
  return (DateArgumentBypass.parse ts).isSome

theorem excluded_alias : admitted r#"var raw = {};
var raw = new Date();
Object.defineProperty(raw, Symbol.toPrimitive, {get: function () {throw new Test262Error();}});
Object.defineProperty(raw, Symbol.toPrimitive, {get: function () {throw new Test262Error();}});
Date(raw);
new Date(raw);
assert.throws(Test262Error, function () {new Date(raw);}, "should observe symbol getter");
"# = false := by kernel_rfl
theorem excluded_getter : admitted r#"var raw = {};
var other = new Date();
Object.defineProperty(raw, Symbol.toPrimitive, {get: function () {throw
new Test262Error();}});
Object.defineProperty(other, Symbol.toPrimitive, {get: function () {throw new Test262Error();}});
Date(raw);
new Date(other);
assert.throws(Test262Error, function () {new Date(raw);}, "should observe symbol getter");
"# = false := by kernel_rfl
theorem excluded_converted : admitted r#"var raw = {};
var other = new Date();
Object.defineProperty(raw, Symbol.toPrimitive, {get: function () {throw new Test262Error();}});
Object.defineProperty(other, Symbol.toPrimitive, {get: function () {throw new Test262Error();}});
new Date(raw);
new Date(other);
assert.throws(Test262Error, function () {new Date(raw);}, "should observe symbol getter");
"# = false := by kernel_rfl
theorem excluded_ordinary : admitted r#"var raw = {};
var other = new Date();
Object.defineProperty(raw, Symbol.toPrimitive, {get: function () {throw new Test262Error();}});
Object.defineProperty(other, Symbol.toPrimitive, {get: function () {throw new Test262Error();}});
Date(raw);
new Date(raw);
assert.throws(Test262Error, function () {new Date(raw);}, "should observe symbol getter");
"# = false := by kernel_rfl
theorem excluded_absent : admitted r#"var raw = {};
var other = new Date();
Object.defineProperty(raw, Symbol.toPrimitive, {get: function () {throw new Test262Error();}});
Date(raw);
new Date(other);
assert.throws(Test262Error, function () {new Date(raw);}, "should observe symbol getter");
"# = false := by kernel_rfl
theorem excluded_method : admitted r#"var raw = {};
var other = new Date();
Object.defineProperty(raw, Symbol.toPrimitive, {value: function () {throw new Test262Error();}});
Object.defineProperty(other, Symbol.toPrimitive, {get: function () {throw new Test262Error();}});
Date(raw);
new Date(other);
assert.throws(Test262Error, function () {new Date(raw);}, "should observe symbol getter");
"# = false := by kernel_rfl

#print axioms JsProof.Test262.DateArgumentBypass.Boundary.excluded_alias
#print axioms JsProof.Test262.DateArgumentBypass.Boundary.excluded_getter
#print axioms JsProof.Test262.DateArgumentBypass.Boundary.excluded_converted
#print axioms JsProof.Test262.DateArgumentBypass.Boundary.excluded_ordinary
#print axioms JsProof.Test262.DateArgumentBypass.Boundary.excluded_absent
#print axioms JsProof.Test262.DateArgumentBypass.Boundary.excluded_method

end JsProof.Test262.DateArgumentBypass.Boundary
