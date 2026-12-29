import Test262DateArgumentThrow
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateArgumentThrow.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := DateArgumentThrow.lexAll s | none
  let c ← DateArgumentThrow.parse ts
  return DateArgumentThrow.check c

theorem accessor_error : checked r#"var payload = Object.defineProperty({}, Symbol.toPrimitive, {get: function() {throw new Test262Error();}});
assert.throws(TypeError, function(){new Date(payload);}, "property access");
"# = some false := by kernel_rfl
theorem method_error : checked r#"var boundary = {};
boundary[Symbol.toPrimitive] = function () {throw new Test262Error();};
assert.throws(TypeError, function(){new Date(boundary);}, "exotic call");
"# = some false := by kernel_rfl

#print axioms JsProof.Test262.DateArgumentThrow.Wrong.accessor_error
#print axioms JsProof.Test262.DateArgumentThrow.Wrong.method_error

end JsProof.Test262.DateArgumentThrow.Wrong
