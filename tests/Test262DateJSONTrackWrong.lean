import Test262DateJSONTrack
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateJSONTrack.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := DateJSONTrack.lexAll s | none
  let c ← DateJSONTrack.parse ts
  return DateJSONTrack.check c

theorem wrong_count : checked r#"var reads = 0, reader;
var calls = 0, caller, argv;
var obj = { get toISOString() {
  reads += 1; reader = this;
  return function() { calls += 1; caller = this; argv = arguments; };
} };
Date.prototype.toJSON.call(obj);
assert.sameValue(reads, 2);
assert.sameValue(reader, obj);
assert.sameValue(caller, obj);
assert.sameValue(calls, 1);
assert.sameValue(argv.length, 0);
"# = some false := by kernel_rfl
theorem bad_argument : checked r#"var calls = 0, caller, argv;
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
assert.sameValue(argv[0],"default");
assert.sameValue(argv.length,1);
"# = some false := by kernel_rfl
theorem no_arguments : checked r#"var calls = 0, caller, argv;
var out = [];
var item = {
 toISOString: function() { return out; },
 toString: function() {throw new Test262Error("unexpected first");},
 valueOf: function() {calls += 1; caller = this; argv = arguments; return 'Infinity';}
};
assert.sameValue(Date.prototype.toJSON.call(item), out);
assert.sameValue(calls, 1);
assert.sameValue(caller, item);
assert.sameValue(argv.length,1);
"# = some false := by kernel_rfl

#print axioms JsProof.Test262.DateJSONTrack.Wrong.wrong_count
#print axioms JsProof.Test262.DateJSONTrack.Wrong.bad_argument
#print axioms JsProof.Test262.DateJSONTrack.Wrong.no_arguments

end JsProof.Test262.DateJSONTrack.Wrong
