import Test262DateArgumentThrow
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateArgumentThrow.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := DateArgumentThrow.lexAll s | return false
  return (DateArgumentThrow.parse ts).isSome

theorem excluded_assignment : admitted r#"var boundary = {};
boundary[Symbol.toStringTag] = function () {throw new Test262Error();};
assert.throws(Test262Error, function(){new Date(boundary);}, "exotic call");
"# = false := by kernel_rfl
theorem excluded_argument : admitted r#"var payload = Object.defineProperty({}, Symbol.toPrimitive, {get: function() {throw new Test262Error();}});
assert.throws(Test262Error, function(){new Date({});}, "property access");
"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"var Symbol = {};
Symbol[Symbol.toPrimitive] = function () {throw new Test262Error();};
assert.throws(Test262Error, function(){new Date(Symbol);}, "exotic call");
"# = false := by kernel_rfl
theorem excluded_line : admitted r#"var payload = Object.defineProperty({}, Symbol.toPrimitive, {get: function() {throw /*
*/ new Test262Error();}});
assert.throws(Test262Error, function(){new Date(payload);}, "property access");
"# = false := by kernel_rfl
theorem excluded_type : admitted r#"var boundary = {};
boundary[Symbol.toPrimitive] = function () {throw new TypeError();};
assert.throws(Test262Error, function(){new Date(boundary);}, "exotic call");
"# = false := by kernel_rfl

#print axioms JsProof.Test262.DateArgumentThrow.Boundary.excluded_assignment
#print axioms JsProof.Test262.DateArgumentThrow.Boundary.excluded_argument
#print axioms JsProof.Test262.DateArgumentThrow.Boundary.excluded_shadow
#print axioms JsProof.Test262.DateArgumentThrow.Boundary.excluded_line
#print axioms JsProof.Test262.DateArgumentThrow.Boundary.excluded_type

end JsProof.Test262.DateArgumentThrow.Boundary
