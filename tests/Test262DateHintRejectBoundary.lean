import Test262DateHintReject
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateHintReject.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := DateHintReject.lexAll s | return false
  return (DateHintReject.parse ts).isSome

theorem excluded_shadow : admitted r#"var String = new Date(8);
assert.sameValue(typeof String[Symbol.toPrimitive], 'function');
assert.throws(TypeError, function() { String[Symbol.toPrimitive](null); });
"# = false := by kernel_rfl
theorem excluded_valid_receiver : admitted r#"assert.sameValue(typeof Date.prototype[Symbol.toPrimitive], 'function');
assert.throws(TypeError, function() { Date.prototype[Symbol.toPrimitive].call({}, 'string'); });
"# = false := by kernel_rfl
theorem excluded_unread : admitted r#"var stamp = new Date(8);
assert.sameValue(typeof stamp[Symbol.toPrimitive], 'function');
assert.throws(TypeError, function() { stamp[Symbol.toPrimitive](null); });
stamp.valueOf();"# = false := by kernel_rfl
theorem excluded_custom : admitted r#"var epoch = new Date(8);
assert.sameValue(typeof epoch[Symbol.toPrimitive], 'function');
assert.throws(TypeError, function() { epoch[Symbol.toPrimitive]({toString:function(){throw 1;}}); });
"# = false := by kernel_rfl

#print axioms JsProof.Test262.DateHintReject.Boundary.excluded_shadow
#print axioms JsProof.Test262.DateHintReject.Boundary.excluded_valid_receiver
#print axioms JsProof.Test262.DateHintReject.Boundary.excluded_unread
#print axioms JsProof.Test262.DateHintReject.Boundary.excluded_custom

end JsProof.Test262.DateHintReject.Boundary
