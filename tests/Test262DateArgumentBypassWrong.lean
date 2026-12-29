import Test262DateArgumentBypass
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateArgumentBypass.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := DateArgumentBypass.lexAll s | none
  let c ← DateArgumentBypass.parse ts
  return DateArgumentBypass.check c

theorem wrong_identity : checked r#"var raw = {};
var other = new Date();
Object.defineProperty(raw, Symbol.toPrimitive, {get: function () {throw new Test262Error();}});
Object.defineProperty(other, Symbol.toPrimitive, {get: function () {throw new Test262Error();}});
Date(raw);
new Date(other);
assert.throws(TypeError, function () {new Date(raw);}, "should observe symbol getter");
"# = some false := by kernel_rfl

#print axioms JsProof.Test262.DateArgumentBypass.Wrong.wrong_identity

end JsProof.Test262.DateArgumentBypass.Wrong
