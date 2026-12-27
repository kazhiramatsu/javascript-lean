import Test262Descriptor
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DescriptorScripts.Controls6

private def checked (m : Modes) (helper : Bool) (s : String) : Option Bool := do
  let .ok ts := SearchScripts.lexAll s | none
  let some p := DescriptorScripts.parse ts | none
  return DescriptorScripts.check m helper p

theorem inherited_read_ok : checked .both false r#"var Make = function() {}; Make.prototype = {x: 5}; var child = new Make();
assert.sameValue(child.x, 5);"# = some true := by kernel_rfl

theorem inherited_read_changed : checked .both false r#"var Make = function() {}; Make.prototype = {x: 5}; var child = new Make();
assert.sameValue(child.x, undefined);"# = some false := by kernel_rfl

theorem shadowing_write_ok : checked .both false r#"var Make = function() {}; Make.prototype = {x: 4}; var child = new Make(); child.x = 7;
assert.sameValue(Make.prototype.x, 4);"# = some true := by kernel_rfl

theorem shadowing_write_changed : checked .both false r#"var Make = function() {}; Make.prototype = {x: 4}; var child = new Make(); child.x = 7;
assert.sameValue(Make.prototype.x, 7);"# = some false := by kernel_rfl

theorem own_undefined_ok : checked .both false r#"var Make = function() {}; Make.prototype = {x: 4}; var child = new Make();
assert.sameValue(Object.getOwnPropertyDescriptor(child, "x"), undefined);"# = some true := by kernel_rfl

theorem own_undefined_changed : checked .both false r#"var Make = function() {}; Make.prototype = {x: 4}; var child = new Make();
assert.sameValue(Object.getOwnPropertyDescriptor(child, "x"), 4);"# = some false := by kernel_rfl

theorem replace_future_ok : checked .both false r#"var Make = function() {}; Make.prototype = {x: 1}; var old = new Make(); Make.prototype = {x: 2}; var next = new Make(); assert.sameValue(next.x, 2);
assert.sameValue(old.x, 1);"# = some true := by kernel_rfl

theorem replace_future_changed : checked .both false r#"var Make = function() {}; Make.prototype = {x: 1}; var old = new Make(); Make.prototype = {x: 2}; var next = new Make(); assert.sameValue(next.x, 2);
assert.sameValue(old.x, 2);"# = some false := by kernel_rfl

theorem reuse_original_ok : checked .both false r#"var Make = function() {}; Make.prototype.x = 8; var child = new Make(); Make.prototype.x = 9;
assert.sameValue(child.x, 9);"# = some true := by kernel_rfl

theorem reuse_original_changed : checked .both false r#"var Make = function() {}; Make.prototype.x = 8; var child = new Make(); Make.prototype.x = 9;
assert.sameValue(child.x, 8);"# = some false := by kernel_rfl

theorem distinct_children_ok : checked .both false r#"var Make = function() {}; var a = new Make(); var b = new Make(); a.x = 4;
assert.sameValue(b.x, undefined);"# = some true := by kernel_rfl

theorem distinct_children_changed : checked .both false r#"var Make = function() {}; var a = new Make(); var b = new Make(); a.x = 4;
assert.sameValue(b.x, 4);"# = some false := by kernel_rfl

theorem other_spelling_ok : checked .both false r#"var Make = function() {}; Make.ptototype = {x: 1}; var child = new Make(); assert.sameValue(Make.ptototype.x, 1);
assert.sameValue(child.x, undefined);"# = some true := by kernel_rfl

theorem other_spelling_changed : checked .both false r#"var Make = function() {}; Make.ptototype = {x: 1}; var child = new Make(); assert.sameValue(Make.ptototype.x, 1);
assert.sameValue(child.x, 1);"# = some false := by kernel_rfl

theorem slot_descriptor_ok : checked .both false r#"var Make = function() {}; var d = Object.getOwnPropertyDescriptor(Make, "prototype"); assert.sameValue(d.enumerable, false); assert.sameValue(d.writable, true);
assert.sameValue(d.configurable, false);"# = some true := by kernel_rfl

theorem slot_descriptor_changed : checked .both false r#"var Make = function() {}; var d = Object.getOwnPropertyDescriptor(Make, "prototype"); assert.sameValue(d.enumerable, false); assert.sameValue(d.writable, true);
assert.sameValue(d.configurable, true);"# = some false := by kernel_rfl

theorem non_object_prototype_ok : checked .both false r#"var Make = function() {}; Make.prototype = 1; var child = new Make();
assert.sameValue(child.x, undefined);"# = some true := by kernel_rfl

theorem non_object_prototype_changed : checked .both false r#"var Make = function() {}; Make.prototype = 1; var child = new Make();
assert.sameValue(child.x, 1);"# = some false := by kernel_rfl

theorem read_current_binding_ok : checked .both false r#"var count = 1; var Read = function() { return count; }; count = 2;
assert.sameValue(Read(), 2);"# = some true := by kernel_rfl

theorem read_current_binding_changed : checked .both false r#"var count = 1; var Read = function() { return count; }; count = 2;
assert.sameValue(Read(), 1);"# = some false := by kernel_rfl

theorem ignore_argument_ok : checked .both false r#"var count = 5; var Read = function(a) { return count; }; var obj = {}; Object.defineProperty(obj, "x", {get: Read});
assert.sameValue(obj.x, 5);"# = some true := by kernel_rfl

theorem ignore_argument_changed : checked .both false r#"var count = 5; var Read = function(a) { return count; }; var obj = {}; Object.defineProperty(obj, "x", {get: Read});
assert.sameValue(obj.x, undefined);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.DescriptorScripts.Controls6.inherited_read_ok
#print axioms JsProof.Test262.DescriptorScripts.Controls6.inherited_read_changed
#print axioms JsProof.Test262.DescriptorScripts.Controls6.shadowing_write_ok
#print axioms JsProof.Test262.DescriptorScripts.Controls6.shadowing_write_changed
#print axioms JsProof.Test262.DescriptorScripts.Controls6.own_undefined_ok
#print axioms JsProof.Test262.DescriptorScripts.Controls6.own_undefined_changed
#print axioms JsProof.Test262.DescriptorScripts.Controls6.replace_future_ok
#print axioms JsProof.Test262.DescriptorScripts.Controls6.replace_future_changed
#print axioms JsProof.Test262.DescriptorScripts.Controls6.reuse_original_ok
#print axioms JsProof.Test262.DescriptorScripts.Controls6.reuse_original_changed
#print axioms JsProof.Test262.DescriptorScripts.Controls6.distinct_children_ok
#print axioms JsProof.Test262.DescriptorScripts.Controls6.distinct_children_changed
#print axioms JsProof.Test262.DescriptorScripts.Controls6.other_spelling_ok
#print axioms JsProof.Test262.DescriptorScripts.Controls6.other_spelling_changed
#print axioms JsProof.Test262.DescriptorScripts.Controls6.slot_descriptor_ok
#print axioms JsProof.Test262.DescriptorScripts.Controls6.slot_descriptor_changed
#print axioms JsProof.Test262.DescriptorScripts.Controls6.non_object_prototype_ok
#print axioms JsProof.Test262.DescriptorScripts.Controls6.non_object_prototype_changed
#print axioms JsProof.Test262.DescriptorScripts.Controls6.read_current_binding_ok
#print axioms JsProof.Test262.DescriptorScripts.Controls6.read_current_binding_changed
#print axioms JsProof.Test262.DescriptorScripts.Controls6.ignore_argument_ok
#print axioms JsProof.Test262.DescriptorScripts.Controls6.ignore_argument_changed

end JsProof.Test262.DescriptorScripts.Controls6
