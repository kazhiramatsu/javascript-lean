import Test262DateHintReject
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateHintReject.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := DateHintReject.lexAll s | none
  let c ← DateHintReject.parse ts
  return DateHintReject.check c

theorem wrappers : checked r#"var stamp = new Date(8);
assert.sameValue(typeof stamp[Symbol.toPrimitive], 'function');
assert.throws(TypeError, function() { stamp[Symbol.toPrimitive](new String('default')); });
assert.throws(TypeError, function() { stamp[Symbol.toPrimitive]({toString:function(){'string';}}); });
assert.throws(TypeError, function() { stamp[Symbol.toPrimitive](null); });
"# = some true := by kernel_rfl
theorem applied : checked r#"assert.sameValue(typeof Date.prototype[Symbol.toPrimitive], 'function');
assert.throws(TypeError, function() { Date.prototype[Symbol.toPrimitive].call(13, 'number'); });
assert.throws(TypeError, function() { Date.prototype[Symbol.toPrimitive].call(true, 'default'); });
assert.throws(TypeError, function() { Date.prototype[Symbol.toPrimitive].call(null, 'invalid'); });
"# = some true := by kernel_rfl
theorem missing : checked r#"var epoch = new Date(8);
assert.sameValue(typeof epoch[Symbol.toPrimitive], 'function');
assert.throws(TypeError, function() { epoch[Symbol.toPrimitive](); });
assert.throws(TypeError, function() { epoch[Symbol.toPrimitive]('string '); });
assert.throws(TypeError, function() { epoch[Symbol.toPrimitive](false); });
"# = some true := by kernel_rfl

#print axioms JsProof.Test262.DateHintReject.Ordinary.wrappers
#print axioms JsProof.Test262.DateHintReject.Ordinary.applied
#print axioms JsProof.Test262.DateHintReject.Ordinary.missing

end JsProof.Test262.DateHintReject.Ordinary
