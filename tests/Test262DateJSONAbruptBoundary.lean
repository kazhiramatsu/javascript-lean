import Test262DateJSONAbrupt
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateJSONAbrupt.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := DateJSONAbrupt.lexAll s | return false
  return (DateJSONAbrupt.parse ts).isSome

theorem excluded_missing : admitted r#"var borrowed = Date.prototype.toJSON;
var val = {get valueOf() { throw new Test262Error('read value'); }};
assert.throws(Test262Error, function() { borrowed.call(txt); });
var txt = {toString: function() { throw new Test262Error('run to string'); },};
assert.throws(Test262Error, function() { borrowed.call(txt); });
var lost = Object.create(null);
assert.throws(TypeError, function() { borrowed.call(lost); });
"# = false := by kernel_rfl
theorem excluded_alias : admitted r#"var borrowed = Date.prototype.toJSON;
var val = {get valueOf() { throw new Test262Error('read value'); }};
assert.throws(Test262Error, function() { borrowed.call(val); });
var borrowed = {toString: function() { throw new Test262Error('run to string'); },};
assert.throws(Test262Error, function() { borrowed.call(borrowed); });
var lost = Object.create(null);
assert.throws(TypeError, function() { borrowed.call(lost); });
"# = false := by kernel_rfl
theorem excluded_jump : admitted r#"var obj1 = {get toISOString() {throw
new Test262Error('read');}};
assert.throws(Test262Error, function() { Date.prototype.toJSON.call(obj1); });
var obj2 = {toISOString() { throw new Test262Error('run'); },};
assert.throws(Test262Error, function() { Date.prototype.toJSON.call(obj2); });
"# = false := by kernel_rfl
theorem excluded_ignored : admitted r#"var obj1 = {get toISOString() {throw new Test262Error('read');}};
assert.throws(Test262Error, function() { Date.prototype.toJSON.call(obj1); });
var obj2 = {toISOString() { throw new Test262Error('run'); },};
assert.throws(Test262Error, function() { Date.prototype.toJSON.call(obj2); });
obj1.valueOf();"# = false := by kernel_rfl
theorem excluded_wrong_key : admitted r#"var borrowed = Date.prototype.toJSON;
var val = {get xxx() { throw new Test262Error('read value'); }};
assert.throws(Test262Error, function() { borrowed.call(val); });
var txt = {toString: function() { throw new Test262Error('run to string'); },};
assert.throws(Test262Error, function() { borrowed.call(txt); });
var lost = Object.create(null);
assert.throws(TypeError, function() { borrowed.call(lost); });
"# = false := by kernel_rfl

#print axioms JsProof.Test262.DateJSONAbrupt.Boundary.excluded_missing
#print axioms JsProof.Test262.DateJSONAbrupt.Boundary.excluded_alias
#print axioms JsProof.Test262.DateJSONAbrupt.Boundary.excluded_jump
#print axioms JsProof.Test262.DateJSONAbrupt.Boundary.excluded_ignored
#print axioms JsProof.Test262.DateJSONAbrupt.Boundary.excluded_wrong_key

end JsProof.Test262.DateJSONAbrupt.Boundary
