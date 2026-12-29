import Test262DateHintReject
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateHintReject.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := DateHintReject.lexAll s | none
  let c ← DateHintReject.parse ts
  return DateHintReject.check c

theorem wrong_box : checked r#"var stamp = new Date(8);
assert.sameValue(typeof stamp[Symbol.toPrimitive], 'function');
assert.throws(RangeError, function() { stamp[Symbol.toPrimitive](new String('default')); });
"# = some false := by kernel_rfl
theorem wrong_receiver : checked r#"assert.sameValue(typeof Date.prototype[Symbol.toPrimitive], 'function');
assert.throws(RangeError, function() { Date.prototype[Symbol.toPrimitive].call(undefined, 'string'); });
"# = some false := by kernel_rfl
theorem valid_string : checked r#"var when = new Date(8);
assert.sameValue(typeof when[Symbol.toPrimitive], 'function');
assert.throws(TypeError, function() { when[Symbol.toPrimitive]('default'); });
"# = some false := by kernel_rfl

#print axioms JsProof.Test262.DateHintReject.Wrong.wrong_box
#print axioms JsProof.Test262.DateHintReject.Wrong.wrong_receiver
#print axioms JsProof.Test262.DateHintReject.Wrong.valid_string

end JsProof.Test262.DateHintReject.Wrong
