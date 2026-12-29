import Test262DateJSONTrack
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateJSONTrack.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := DateJSONTrack.lexAll s | return false
  return (DateJSONTrack.parse ts).isSome

theorem excluded_jump : admitted r#"var calls = 0, caller, argv;
var out = new Boolean(true);
var item = {
 toISOString: function() { return out; },
 toString: function() {throw new Test262Error("unexpected first");},
 valueOf: function() {throw new Test262Error("unexpected second");},
};
item[Symbol.toPrimitive] = function() {
 calls += 1; caller = this; argv = arguments; return
2.50;
};
assert.sameValue(Date.prototype.toJSON.call(item), out);
assert.sameValue(calls, 1);
assert.sameValue(caller, item);
assert.sameValue(argv[0],"number");
assert.sameValue(argv.length,1);
"# = false := by kernel_rfl
theorem excluded_alias : admitted r#"var reads = 0, reader;
var calls = 0, caller, caller;
var obj = { get toISOString() {
  reads += 1; reader = this;
  return function() { calls += 1; caller = this; caller = arguments; };
} };
Date.prototype.toJSON.call(obj);
assert.sameValue(reads, 1);
assert.sameValue(reader, obj);
assert.sameValue(caller, obj);
assert.sameValue(calls, 1);
assert.sameValue(caller.length, 0);
"# = false := by kernel_rfl
theorem excluded_binding : admitted r#"var calls = 0, caller, argv;
var out = [];
var item = {
 toISOString: function() { return item; },
 toString: function() {throw new Test262Error("unexpected first");},
 valueOf: function() {calls += 1; caller = this; argv = arguments; return 'Infinity';}
};
assert.sameValue(Date.prototype.toJSON.call(item), out);
assert.sameValue(calls, 1);
assert.sameValue(caller, item);
assert.sameValue(argv.length,0);
"# = false := by kernel_rfl
theorem excluded_other : admitted r#"var reads = 0, reader;
var calls = 0, caller, argv;
var obj = { get toISOString() {
  reads += 1; reader = this;
  return function() { calls += 1; caller = this; argv = obj; };
} };
Date.prototype.toJSON.call(obj);
assert.sameValue(reads, 1);
assert.sameValue(reader, obj);
assert.sameValue(caller, obj);
assert.sameValue(calls, 1);
assert.sameValue(argv.length, 0);
"# = false := by kernel_rfl
theorem excluded_hook : admitted r#"var calls = 0, caller, argv;
var out = new Boolean(true);
var item = {
 toISOString: function() { return out; },
 toString: function() {throw new Test262Error("unexpected first");},
 valueOf: function() {throw new Test262Error("unexpected second");},
};
item[Symbol.toStringTag] = function() {
 calls += 1; caller = this; argv = arguments; return 2.50;
};
assert.sameValue(Date.prototype.toJSON.call(item), out);
assert.sameValue(calls, 1);
assert.sameValue(caller, item);
assert.sameValue(argv[0],"number");
assert.sameValue(argv.length,1);
"# = false := by kernel_rfl

#print axioms JsProof.Test262.DateJSONTrack.Boundary.excluded_jump
#print axioms JsProof.Test262.DateJSONTrack.Boundary.excluded_alias
#print axioms JsProof.Test262.DateJSONTrack.Boundary.excluded_binding
#print axioms JsProof.Test262.DateJSONTrack.Boundary.excluded_other
#print axioms JsProof.Test262.DateJSONTrack.Boundary.excluded_hook

end JsProof.Test262.DateJSONTrack.Boundary
