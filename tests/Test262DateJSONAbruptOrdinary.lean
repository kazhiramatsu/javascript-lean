import Test262DateJSONAbrupt
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateJSONAbrupt.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := DateJSONAbrupt.lexAll s | none
  let c ← DateJSONAbrupt.parse ts
  return DateJSONAbrupt.check c

theorem lookup_and_call : checked r#"var obj1 = {get toISOString() {throw new Test262Error('read');}};
assert.throws(Test262Error, function() { Date.prototype.toJSON.call(obj1); });
var obj2 = {toISOString() { throw new Test262Error('run'); },};
assert.throws(Test262Error, function() { Date.prototype.toJSON.call(obj2); });
"# = some true := by kernel_rfl
theorem conversion_order : checked r#"var borrowed = Date.prototype.toJSON;
var val = {get valueOf() { throw new Test262Error('read value'); }};
assert.throws(Test262Error, function() { borrowed.call(val); });
var txt = {toString: function() { throw new Test262Error('run to string'); },};
assert.throws(Test262Error, function() { borrowed.call(txt); });
var lost = Object.create(null);
assert.throws(TypeError, function() { borrowed.call(lost); });
"# = some true := by kernel_rfl
theorem not_callable : checked r#"var blank = Object.create(null);
assert.throws(TypeError, function() { Date.prototype.toJSON.call(blank); });
"# = some true := by kernel_rfl

#print axioms JsProof.Test262.DateJSONAbrupt.Ordinary.lookup_and_call
#print axioms JsProof.Test262.DateJSONAbrupt.Ordinary.conversion_order
#print axioms JsProof.Test262.DateJSONAbrupt.Ordinary.not_callable

end JsProof.Test262.DateJSONAbrupt.Ordinary
