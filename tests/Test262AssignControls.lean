import Test262Assign
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.Assignments.Controls

private def checked (compare : Bool) (source : String) : Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => check compare ss
    | none => false
  | .error _ => false

theorem setter_commits : checked false r#"var value1 = 0;
var target = { set foo(val) { value1 = val; throw new Test262Error(); } };
assert.throws(Test262Error, function() {
  Object.assign(target, { a: 1 }, { foo: 2 }, { a: 3 });
});
assert.sameValue(target.a, 1);
assert.sameValue(value1, 2);"# = true := by kernel_rfl

theorem setter_no_rollback : checked false r#"var value1 = 0;
var target = { set foo(val) { value1 = val; throw new Test262Error(); } };
assert.throws(Test262Error, function() {
  Object.assign(target, { a: 1 }, { foo: 2 }, { a: 3 });
});
assert.sameValue(target.a, 1);
assert.sameValue(value1, 0);"# = false := by kernel_rfl

theorem following_source_skipped : checked false r#"var value1 = 0;
var target = { set foo(val) { value1 = val; throw new Test262Error(); } };
assert.throws(Test262Error, function() {
  Object.assign(target, { a: 1 }, { foo: 2 }, { a: 3 });
});
assert.sameValue(target.a, 3);
assert.sameValue(value1, 2);"# = false := by kernel_rfl

theorem setter_preserves_error : checked false r#"var value1 = 0;
var target = { set foo(val) { value1 = val; throw new Test262Error(); } };
assert.throws(TypeError, function() {
  Object.assign(target, { a: 1 }, { foo: 2 }, { a: 3 });
});
assert.sameValue(target.a, 1);
assert.sameValue(value1, 2);"# = false := by kernel_rfl

theorem restricted_throw : checked false r#"var value1 = 0;
var target = { set foo(val) { value1 = val; throw /*
*/ new Test262Error(); } };
assert.throws(Test262Error, function() {
  Object.assign(target, { a: 1 }, { foo: 2 }, { a: 3 });
});
assert.sameValue(target.a, 1);
assert.sameValue(value1, 2);"# = false := by kernel_rfl

theorem index_string_symbol_order : checked true r#"var log = [];
var sym1 = Symbol("same");
var sym2 = Symbol("same");
var source = {};
Object.defineProperty(source, sym2, {
  get: function(){ log.push("sym2") }, enumerable: true, configurable: true,
});
Object.defineProperty(source, "9", {
  get: function(){ log.push("9") }, enumerable: true, configurable: true,
});
Object.defineProperty(source, "z", {
  get: function(){ log.push("z") }, enumerable: true, configurable: true,
});
Object.defineProperty(source, sym1, {
  get: function(){ log.push("sym1") }, enumerable: true, configurable: true,
});
Object.defineProperty(source, "2", {
  get: function(){ log.push("2") }, enumerable: true, configurable: true,
});
Object.assign({}, source);
assert.compareArray(log, ["2","9","z","sym2","sym1"]);"# = true := by kernel_rfl

theorem reversed_symbols : checked true r#"var log = [];
var sym1 = Symbol("same");
var sym2 = Symbol("same");
var source = {};
Object.defineProperty(source, sym2, {
  get: function(){ log.push("sym2") }, enumerable: true, configurable: true,
});
Object.defineProperty(source, "9", {
  get: function(){ log.push("9") }, enumerable: true, configurable: true,
});
Object.defineProperty(source, "z", {
  get: function(){ log.push("z") }, enumerable: true, configurable: true,
});
Object.defineProperty(source, sym1, {
  get: function(){ log.push("sym1") }, enumerable: true, configurable: true,
});
Object.defineProperty(source, "2", {
  get: function(){ log.push("2") }, enumerable: true, configurable: true,
});
Object.assign({}, source);
assert.compareArray(log, ["2","9","z","sym1","sym2"]);"# = false := by kernel_rfl

theorem unsorted_indices : checked true r#"var log = [];
var sym1 = Symbol("same");
var sym2 = Symbol("same");
var source = {};
Object.defineProperty(source, sym2, {
  get: function(){ log.push("sym2") }, enumerable: true, configurable: true,
});
Object.defineProperty(source, "9", {
  get: function(){ log.push("9") }, enumerable: true, configurable: true,
});
Object.defineProperty(source, "z", {
  get: function(){ log.push("z") }, enumerable: true, configurable: true,
});
Object.defineProperty(source, sym1, {
  get: function(){ log.push("sym1") }, enumerable: true, configurable: true,
});
Object.defineProperty(source, "2", {
  get: function(){ log.push("2") }, enumerable: true, configurable: true,
});
Object.assign({}, source);
assert.compareArray(log, ["9","2","z","sym2","sym1"]);"# = false := by kernel_rfl

theorem get_precedes_set : checked false r#"var target = Object.freeze({ foo: 1 });
var source = { get foo() { throw new Test262Error(); } };
assert.throws(Test262Error, function() { Object.assign(target, source); });
assert.sameValue(target.foo, 1);"# = true := by kernel_rfl

theorem target_precheck_unsound : checked false r#"var target = Object.freeze({ foo: 1 });
var source = { get foo() { throw new Test262Error(); } };
assert.throws(TypeError, function() { Object.assign(target, source); });
assert.sameValue(target.foo, 1);"# = false := by kernel_rfl

theorem aliasing : checked false r#"var target = {};
var result = Object.assign(target, { a: 1 }, target, null, { a: 2 }, target);
assert.sameValue(result, target);
assert.sameValue(target.a, 2);"# = true := by kernel_rfl

theorem overwritten : checked false r#"var target = {};
var result = Object.assign(target, { a: 1 }, target, null, { a: 2 }, target);
assert.sameValue(result, target);
assert.sameValue(target.a, 1);"# = false := by kernel_rfl

theorem readonly_string : checked false r#"assert.throws(TypeError, () => { Object.assign("s", [1]); });"# = true := by kernel_rfl

theorem readonly_error_type : checked false r#"assert.throws(Test262Error, () => { Object.assign("s", [1]); });"# = false := by kernel_rfl

theorem nullish : checked false r#"assert.throws(TypeError, function() { Object.assign(undefined, null); });"# = true := by kernel_rfl

theorem self_copy : checked false r#"var target = { a: 2 }; var result = Object.assign(target, target);
assert.sameValue(result, target); assert.sameValue(result.a, 2);"# = true := by kernel_rfl

theorem false_primitive : checked false r#"var result = Object.assign(false, { a: true });
assert.sameValue(result.valueOf(), false);"# = true := by kernel_rfl

theorem string_units : checked false r#"var result = Object.assign({}, "\uD83D\uDE00");
assert.sameValue(result[0], "\uD83D"); assert.sameValue(result[1], "\uDE00");"# = true := by kernel_rfl

theorem nonenumerable : checked false r#"var source = Object.defineProperty({}, "a", { value: 7, enumerable: false });
var result = Object.assign({a: 2}, source); assert.sameValue(result.a, 7);"# = false := by kernel_rfl

theorem immutable_preserved : checked false r#"var target = Object.freeze({ a: 3 });
assert.throws(TypeError, function() { Object.assign(target, {a: 3}); });
assert.sameValue(target.a, 3);"# = true := by kernel_rfl

end JsProof.Test262.Assignments.Controls

#print axioms JsProof.Test262.Assignments.Controls.setter_commits
#print axioms JsProof.Test262.Assignments.Controls.setter_no_rollback
#print axioms JsProof.Test262.Assignments.Controls.following_source_skipped
#print axioms JsProof.Test262.Assignments.Controls.setter_preserves_error
#print axioms JsProof.Test262.Assignments.Controls.restricted_throw
#print axioms JsProof.Test262.Assignments.Controls.index_string_symbol_order
#print axioms JsProof.Test262.Assignments.Controls.reversed_symbols
#print axioms JsProof.Test262.Assignments.Controls.unsorted_indices
#print axioms JsProof.Test262.Assignments.Controls.get_precedes_set
#print axioms JsProof.Test262.Assignments.Controls.target_precheck_unsound
#print axioms JsProof.Test262.Assignments.Controls.aliasing
#print axioms JsProof.Test262.Assignments.Controls.overwritten
#print axioms JsProof.Test262.Assignments.Controls.readonly_string
#print axioms JsProof.Test262.Assignments.Controls.readonly_error_type
#print axioms JsProof.Test262.Assignments.Controls.nullish
#print axioms JsProof.Test262.Assignments.Controls.self_copy
#print axioms JsProof.Test262.Assignments.Controls.false_primitive
#print axioms JsProof.Test262.Assignments.Controls.string_units
#print axioms JsProof.Test262.Assignments.Controls.nonenumerable
#print axioms JsProof.Test262.Assignments.Controls.immutable_preserved
