import Test262Descriptor
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DescriptorScripts.Controls10

private def checked (m : Modes) (helper : Bool) (s : String) : Option Bool := do
  let .ok ts := SearchScripts.lexAll s | none
  let some p := DescriptorScripts.parse ts | none
  return DescriptorScripts.check m helper p

theorem read_result_ok : checked .both true r#"var obj = {x: 3}; verifyEqualTo(obj, "x", 3);
assert.sameValue(obj.x, 3);"# = some true := by kernel_rfl

theorem read_result_changed : checked .both true r#"var obj = {x: 3}; verifyEqualTo(obj, "x", 3);
assert.sameValue(obj.x, undefined);"# = some false := by kernel_rfl

theorem trial_restore_ok : checked .both true r#"var obj = {x: 4}; verifyWritable(obj, "x");
assert.sameValue(obj.x, 4);"# = some true := by kernel_rfl

theorem trial_restore_changed : checked .both true r#"var obj = {x: 4}; verifyWritable(obj, "x");
assert.sameValue(obj.x, 3);"# = some false := by kernel_rfl

theorem explicit_trial_ok : checked .both true r#"var obj = {x: 4}; verifyWritable(obj, "x", undefined, 99);
assert.sameValue(obj.x, 4);"# = some true := by kernel_rfl

theorem explicit_trial_changed : checked .both true r#"var obj = {x: 4}; verifyWritable(obj, "x", undefined, 99);
assert.sameValue(obj.x, 99);"# = some false := by kernel_rfl

theorem trial_setter_ok : checked .both true r#"var obj = {}; Object.defineProperty(obj, "x", {set: function(v) { this.saved = v; }}); verifyWritable(obj, "x", "saved");
assert.sameValue(obj.hasOwnProperty("saved"), true);"# = some true := by kernel_rfl

theorem trial_setter_changed : checked .both true r#"var obj = {}; Object.defineProperty(obj, "x", {set: function(v) { this.saved = v; }}); verifyWritable(obj, "x", "saved");
assert.sameValue(obj.hasOwnProperty("saved"), false);"# = some false := by kernel_rfl

theorem setter_restore_ok : checked .both true r#"var obj = {saved: 4}; Object.defineProperty(obj, "x", {set: function(v) { this.saved = v; }, get: function() { return this.saved; }}); verifyWritable(obj, "x", "saved", 88);
assert.sameValue(obj.saved, 4);"# = some true := by kernel_rfl

theorem setter_restore_changed : checked .both true r#"var obj = {saved: 4}; Object.defineProperty(obj, "x", {set: function(v) { this.saved = v; }, get: function() { return this.saved; }}); verifyWritable(obj, "x", "saved", 88);
assert.sameValue(obj.saved, 88);"# = some false := by kernel_rfl

theorem inherited_trial_ok : checked .both true r#"var obj = Object.create({x: 3}); verifyWritable(obj, "x", "x");
assert.sameValue(obj.hasOwnProperty("x"), false);"# = some true := by kernel_rfl

theorem inherited_trial_changed : checked .both true r#"var obj = Object.create({x: 3}); verifyWritable(obj, "x", "x");
assert.sameValue(obj.hasOwnProperty("x"), true);"# = some false := by kernel_rfl

theorem nonwritable_ok : checked .both true r#"var obj = {}; Object.defineProperty(obj, "x", {value: 6}); verifyNotWritable(obj, "x");
assert.sameValue(obj.x, 6);"# = some true := by kernel_rfl

theorem nonwritable_changed : checked .both true r#"var obj = {}; Object.defineProperty(obj, "x", {value: 6}); verifyNotWritable(obj, "x");
assert.sameValue(obj.x, 5);"# = some false := by kernel_rfl

theorem not_extensible_ok : checked .both true r#"var obj = []; Object.preventExtensions(obj); verifyNotWritable(obj, "newProp", "readBack");
assert.sameValue(obj.hasOwnProperty("newProp"), false);"# = some true := by kernel_rfl

theorem not_extensible_changed : checked .both true r#"var obj = []; Object.preventExtensions(obj); verifyNotWritable(obj, "newProp", "readBack");
assert.sameValue(obj.hasOwnProperty("newProp"), true);"# = some false := by kernel_rfl

theorem deleted_after_probe_ok : checked .both true r#"var obj = {x: 3}; verifyConfigurable(obj, "x");
assert.sameValue(obj.x, undefined);"# = some true := by kernel_rfl

theorem deleted_after_probe_changed : checked .both true r#"var obj = {x: 3}; verifyConfigurable(obj, "x");
assert.sameValue(obj.x, 3);"# = some false := by kernel_rfl

theorem retained_after_probe_ok : checked .both true r#"var obj = {}; Object.defineProperty(obj, "x", {value: 3}); verifyNotConfigurable(obj, "x"); verifyNotEnumerable(obj, "x");
assert.sameValue(obj.x, 3);"# = some true := by kernel_rfl

theorem retained_after_probe_changed : checked .both true r#"var obj = {}; Object.defineProperty(obj, "x", {value: 3}); verifyNotConfigurable(obj, "x"); verifyNotEnumerable(obj, "x");
assert.sameValue(obj.x, undefined);"# = some false := by kernel_rfl

theorem symbol_enumerable_ok : checked .both true r#"var k = Symbol("s"); var obj = {}; obj[k] = 4; verifyEnumerable(obj, k);
assert.sameValue(obj[k], 4);"# = some true := by kernel_rfl

theorem symbol_enumerable_changed : checked .both true r#"var k = Symbol("s"); var obj = {}; obj[k] = 4; verifyEnumerable(obj, k);
assert.sameValue(obj[k], undefined);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.DescriptorScripts.Controls10.read_result_ok
#print axioms JsProof.Test262.DescriptorScripts.Controls10.read_result_changed
#print axioms JsProof.Test262.DescriptorScripts.Controls10.trial_restore_ok
#print axioms JsProof.Test262.DescriptorScripts.Controls10.trial_restore_changed
#print axioms JsProof.Test262.DescriptorScripts.Controls10.explicit_trial_ok
#print axioms JsProof.Test262.DescriptorScripts.Controls10.explicit_trial_changed
#print axioms JsProof.Test262.DescriptorScripts.Controls10.trial_setter_ok
#print axioms JsProof.Test262.DescriptorScripts.Controls10.trial_setter_changed
#print axioms JsProof.Test262.DescriptorScripts.Controls10.setter_restore_ok
#print axioms JsProof.Test262.DescriptorScripts.Controls10.setter_restore_changed
#print axioms JsProof.Test262.DescriptorScripts.Controls10.inherited_trial_ok
#print axioms JsProof.Test262.DescriptorScripts.Controls10.inherited_trial_changed
#print axioms JsProof.Test262.DescriptorScripts.Controls10.nonwritable_ok
#print axioms JsProof.Test262.DescriptorScripts.Controls10.nonwritable_changed
#print axioms JsProof.Test262.DescriptorScripts.Controls10.not_extensible_ok
#print axioms JsProof.Test262.DescriptorScripts.Controls10.not_extensible_changed
#print axioms JsProof.Test262.DescriptorScripts.Controls10.deleted_after_probe_ok
#print axioms JsProof.Test262.DescriptorScripts.Controls10.deleted_after_probe_changed
#print axioms JsProof.Test262.DescriptorScripts.Controls10.retained_after_probe_ok
#print axioms JsProof.Test262.DescriptorScripts.Controls10.retained_after_probe_changed
#print axioms JsProof.Test262.DescriptorScripts.Controls10.symbol_enumerable_ok
#print axioms JsProof.Test262.DescriptorScripts.Controls10.symbol_enumerable_changed

end JsProof.Test262.DescriptorScripts.Controls10
