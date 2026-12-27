import Test262Descriptor
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DescriptorScripts.Controls8

private def checked (m : Modes) (helper : Bool) (s : String) : Option Bool := do
  let .ok ts := SearchScripts.lexAll s | none
  let some p := DescriptorScripts.parse ts | none
  return DescriptorScripts.check m helper p

theorem deferred_name_ok : checked .both false r#"var a = [1]; var out = {}; out[a] = Object.defineProperty(a, "0", {value: 2});
assert.sameValue(out["2"], a);"# = some true := by kernel_rfl

theorem deferred_name_changed : checked .both false r#"var a = [1]; var out = {}; out[a] = Object.defineProperty(a, "0", {value: 2});
assert.sameValue(out["2"], undefined);"# = some false := by kernel_rfl

theorem old_name_absent_ok : checked .both false r#"var a = [1]; var out = {}; out[a] = Object.defineProperty(a, "0", {value: 2});
assert.sameValue(out["1"], undefined);"# = some true := by kernel_rfl

theorem old_name_absent_changed : checked .both false r#"var a = [1]; var out = {}; out[a] = Object.defineProperty(a, "0", {value: 2});
assert.sameValue(out["1"], a);"# = some false := by kernel_rfl

theorem capture_before_rhs_ok : checked .both false r#"var key = "a"; var obj = {}; var SetKey = function(v) { key = v; }; obj[key] = SetKey(); assert.sameValue(key, undefined);
assert.sameValue(obj.hasOwnProperty("a"), true);"# = some true := by kernel_rfl

theorem capture_before_rhs_changed : checked .both false r#"var key = "a"; var obj = {}; var SetKey = function(v) { key = v; }; obj[key] = SetKey(); assert.sameValue(key, undefined);
assert.sameValue(obj.hasOwnProperty("a"), false);"# = some false := by kernel_rfl

theorem abrupt_rhs_ok : checked .both false r#"var k = {}; var obj = {}; var a = {}; Object.preventExtensions(a); assert.throws(TypeError, function() { obj[k] = Object.defineProperty(a, "x", {value: 3}); });
assert.sameValue(obj.x, undefined);"# = some true := by kernel_rfl

theorem abrupt_rhs_changed : checked .both false r#"var k = {}; var obj = {}; var a = {}; Object.preventExtensions(a); assert.throws(TypeError, function() { obj[k] = Object.defineProperty(a, "x", {value: 3}); });
assert.sameValue(obj.x, 3);"# = some false := by kernel_rfl

theorem nested_data_ok : checked .both false r#"var obj = {inner: {x: 2}}; obj.inner.x = 5;
assert.sameValue(obj.inner.x, 5);"# = some true := by kernel_rfl

theorem nested_data_changed : checked .both false r#"var obj = {inner: {x: 2}}; obj.inner.x = 5;
assert.sameValue(obj.inner.x, 2);"# = some false := by kernel_rfl

theorem nested_delete_ok : checked .both false r#"var obj = {a: {x: 4}}; delete obj.a.x;
assert.sameValue(obj.a.x, undefined);"# = some true := by kernel_rfl

theorem nested_delete_changed : checked .both false r#"var obj = {a: {x: 4}}; delete obj.a.x;
assert.sameValue(obj.a.x, 4);"# = some false := by kernel_rfl

theorem pointed_key_ok : checked .both false r#"var obj = {a: {x: 1}}; var ref = {name: "x"}; obj["a"][ref.name] = 7;
assert.sameValue(obj.a.x, 7);"# = some true := by kernel_rfl

theorem pointed_key_changed : checked .both false r#"var obj = {a: {x: 1}}; var ref = {name: "x"}; obj["a"][ref.name] = 7;
assert.sameValue(obj.a.x, 1);"# = some false := by kernel_rfl

theorem chain_own_ok : checked .both false r#"var root = {a: {x: 4}};
assert.sameValue(root.a.hasOwnProperty("x"), true);"# = some true := by kernel_rfl

theorem chain_own_changed : checked .both false r#"var root = {a: {x: 4}};
assert.sameValue(root.a.hasOwnProperty("x"), false);"# = some false := by kernel_rfl

theorem chain_enumerable_ok : checked .both false r#"var root = {a: {}}; Object.defineProperty(root.a, "x", {value: 2});
assert.sameValue(root.a.propertyIsEnumerable("x"), false);"# = some true := by kernel_rfl

theorem chain_enumerable_changed : checked .both false r#"var root = {a: {}}; Object.defineProperty(root.a, "x", {value: 2});
assert.sameValue(root.a.propertyIsEnumerable("x"), true);"# = some false := by kernel_rfl

theorem via_return_ok : checked .both false r#"var a = {}; var Read = function() { return a; }; Read().x = 6;
assert.sameValue(a.x, 6);"# = some true := by kernel_rfl

theorem via_return_changed : checked .both false r#"var a = {}; var Read = function() { return a; }; Read().x = 6;
assert.sameValue(a.x, undefined);"# = some false := by kernel_rfl

theorem prototype_delete_ok : checked .both false r#"var F = function() {}; F.prototype = {x: 9}; var inst = new F(); delete F.prototype.x;
assert.sameValue(inst.x, undefined);"# = some true := by kernel_rfl

theorem prototype_delete_changed : checked .both false r#"var F = function() {}; F.prototype = {x: 9}; var inst = new F(); delete F.prototype.x;
assert.sameValue(inst.x, 9);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.DescriptorScripts.Controls8.deferred_name_ok
#print axioms JsProof.Test262.DescriptorScripts.Controls8.deferred_name_changed
#print axioms JsProof.Test262.DescriptorScripts.Controls8.old_name_absent_ok
#print axioms JsProof.Test262.DescriptorScripts.Controls8.old_name_absent_changed
#print axioms JsProof.Test262.DescriptorScripts.Controls8.capture_before_rhs_ok
#print axioms JsProof.Test262.DescriptorScripts.Controls8.capture_before_rhs_changed
#print axioms JsProof.Test262.DescriptorScripts.Controls8.abrupt_rhs_ok
#print axioms JsProof.Test262.DescriptorScripts.Controls8.abrupt_rhs_changed
#print axioms JsProof.Test262.DescriptorScripts.Controls8.nested_data_ok
#print axioms JsProof.Test262.DescriptorScripts.Controls8.nested_data_changed
#print axioms JsProof.Test262.DescriptorScripts.Controls8.nested_delete_ok
#print axioms JsProof.Test262.DescriptorScripts.Controls8.nested_delete_changed
#print axioms JsProof.Test262.DescriptorScripts.Controls8.pointed_key_ok
#print axioms JsProof.Test262.DescriptorScripts.Controls8.pointed_key_changed
#print axioms JsProof.Test262.DescriptorScripts.Controls8.chain_own_ok
#print axioms JsProof.Test262.DescriptorScripts.Controls8.chain_own_changed
#print axioms JsProof.Test262.DescriptorScripts.Controls8.chain_enumerable_ok
#print axioms JsProof.Test262.DescriptorScripts.Controls8.chain_enumerable_changed
#print axioms JsProof.Test262.DescriptorScripts.Controls8.via_return_ok
#print axioms JsProof.Test262.DescriptorScripts.Controls8.via_return_changed
#print axioms JsProof.Test262.DescriptorScripts.Controls8.prototype_delete_ok
#print axioms JsProof.Test262.DescriptorScripts.Controls8.prototype_delete_changed

end JsProof.Test262.DescriptorScripts.Controls8
