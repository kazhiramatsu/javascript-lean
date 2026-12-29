import Test262DateJSONTrack
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateJSONTrack.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := DateJSONTrack.lexAll s | none
  let c ← DateJSONTrack.parse ts
  return DateJSONTrack.check c

theorem returned_function : checked r#"var reads = 0, reader;
var calls = 0, caller, argv;
var obj = { get toISOString() {
  reads += 1; reader = this;
  return function() { calls += 1; caller = this; argv = arguments; };
} };
Date.prototype.toJSON.call(obj);
assert.sameValue(reads, 1);
assert.sameValue(reader, obj);
assert.sameValue(caller, obj);
assert.sameValue(calls, 1);
assert.sameValue(argv.length, 0);
"# = some true := by kernel_rfl
theorem symbol_this : checked r#"var calls = 0, caller, argv;
var out = new Boolean(true);
var item = {
 toISOString: function() { return out; },
 toString: function() {throw new Test262Error("unexpected first");},
 valueOf: function() {throw new Test262Error("unexpected second");},
};
item[Symbol.toPrimitive] = function() {
 calls += 1; caller = this; argv = arguments; return 2.50;
};
assert.sameValue(Date.prototype.toJSON.call(item), out);
assert.sameValue(calls, 1);
assert.sameValue(caller, item);
assert.sameValue(argv[0],"number");
assert.sameValue(argv.length,1);
"# = some true := by kernel_rfl
theorem text_not_numeric : checked r#"var calls = 0, caller, argv;
var out = [];
var item = {
 toISOString: function() { return out; },
 toString: function() {throw new Test262Error("unexpected first");},
 valueOf: function() {calls += 1; caller = this; argv = arguments; return 'Infinity';}
};
assert.sameValue(Date.prototype.toJSON.call(item), out);
assert.sameValue(calls, 1);
assert.sameValue(caller, item);
assert.sameValue(argv.length,0);
"# = some true := by kernel_rfl

#print axioms JsProof.Test262.DateJSONTrack.Ordinary.returned_function
#print axioms JsProof.Test262.DateJSONTrack.Ordinary.symbol_this
#print axioms JsProof.Test262.DateJSONTrack.Ordinary.text_not_numeric

end JsProof.Test262.DateJSONTrack.Ordinary
