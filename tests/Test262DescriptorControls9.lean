import Test262Descriptor
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DescriptorScripts.Controls9

private def checked (m : Modes) (helper : Bool) (s : String) : Option Bool := do
  let .ok ts := SearchScripts.lexAll s | none
  let some p := DescriptorScripts.parse ts | none
  return DescriptorScripts.check m helper p

theorem empty_escape_ok : checked .both false r#"var a = (function() { return arguments; })();
assert.sameValue(a.length, 0);"# = some true := by kernel_rfl

theorem empty_escape_changed : checked .both false r#"var a = (function() { return arguments; })();
assert.sameValue(a.length, 1);"# = some false := by kernel_rfl

theorem two_values_ok : checked .both false r#"var a = (function() { return arguments; }(5, 7));
assert.sameValue(a[1], 7);"# = some true := by kernel_rfl

theorem two_values_changed : checked .both false r#"var a = (function() { return arguments; }(5, 7));
assert.sameValue(a[1], 5);"# = some false := by kernel_rfl

theorem ordinary_length_ok : checked .both false r#"var a = (function() { return arguments; }(5, 7)); a.length = 0;
assert.sameValue(a[1], 7);"# = some true := by kernel_rfl

theorem ordinary_length_changed : checked .both false r#"var a = (function() { return arguments; }(5, 7)); a.length = 0;
assert.sameValue(a[1], undefined);"# = some false := by kernel_rfl

theorem non_enumerable_length_ok : checked .both false r#"var a = (function() { return arguments; }(2)); var d = Object.getOwnPropertyDescriptor(a, "length"); assert.sameValue(d.configurable, true);
assert.sameValue(d.enumerable, false);"# = some true := by kernel_rfl

theorem non_enumerable_length_changed : checked .both false r#"var a = (function() { return arguments; }(2)); var d = Object.getOwnPropertyDescriptor(a, "length"); assert.sameValue(d.configurable, true);
assert.sameValue(d.enumerable, true);"# = some false := by kernel_rfl

theorem escaped_capture_ok : checked .both false r#"var a; (function capture(x) { a = arguments; }(6));
assert.sameValue(a[0], 6);"# = some true := by kernel_rfl

theorem escaped_capture_changed : checked .both false r#"var a; (function capture(x) { a = arguments; }(6));
assert.sameValue(a[0], undefined);"# = some false := by kernel_rfl

theorem escaped_write_ok : checked .both false r#"var a; (function capture(x) { a = arguments; }(6)); a[0] = 8;
assert.sameValue(a[0], 8);"# = some true := by kernel_rfl

theorem escaped_write_changed : checked .both false r#"var a; (function capture(x) { a = arguments; }(6)); a[0] = 8;
assert.sameValue(a[0], 6);"# = some false := by kernel_rfl

theorem escaped_extend_ok : checked .both false r#"var a = (function() { return arguments; })(); a[9] = 12;
assert.sameValue(a.length, 0);"# = some true := by kernel_rfl

theorem escaped_extend_changed : checked .both false r#"var a = (function() { return arguments; })(); a[9] = 12;
assert.sameValue(a.length, 10);"# = some false := by kernel_rfl

theorem field_getter_ok : checked .both false r#"var a = {x: 4}; Object.defineProperty(a, "y", {get: function() { return this.x; }});
assert.sameValue(a.y, 4);"# = some true := by kernel_rfl

theorem field_getter_changed : checked .both false r#"var a = {x: 4}; Object.defineProperty(a, "y", {get: function() { return this.x; }});
assert.sameValue(a.y, undefined);"# = some false := by kernel_rfl

theorem child_getter_ok : checked .both false r#"var proto = {x: 4}; Object.defineProperty(proto, "y", {get: function() { return this.x; }}); var obj = Object.create(proto); obj.x = 6;
assert.sameValue(obj.y, 6);"# = some true := by kernel_rfl

theorem child_getter_changed : checked .both false r#"var proto = {x: 4}; Object.defineProperty(proto, "y", {get: function() { return this.x; }}); var obj = Object.create(proto); obj.x = 6;
assert.sameValue(obj.y, 4);"# = some false := by kernel_rfl

theorem child_setter_ok : checked .both false r#"var proto = {x: 4}; Object.defineProperty(proto, "y", {set: function(v) { this.x = v; }}); var obj = Object.create(proto); obj.y = 9; assert.sameValue(proto.x, 4);
assert.sameValue(obj.x, 9);"# = some true := by kernel_rfl

theorem child_setter_changed : checked .both false r#"var proto = {x: 4}; Object.defineProperty(proto, "y", {set: function(v) { this.x = v; }}); var obj = Object.create(proto); obj.y = 9; assert.sameValue(proto.x, 4);
assert.sameValue(obj.x, 4);"# = some false := by kernel_rfl

theorem hoisted_getter_ok : checked .both false r#"var obj = {}; Object.defineProperty(obj, "x", {get: getIt}); function getIt() { return 5; }
assert.sameValue(obj.x, 5);"# = some true := by kernel_rfl

theorem hoisted_getter_changed : checked .both false r#"var obj = {}; Object.defineProperty(obj, "x", {get: getIt}); function getIt() { return 5; }
assert.sameValue(obj.x, undefined);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.DescriptorScripts.Controls9.empty_escape_ok
#print axioms JsProof.Test262.DescriptorScripts.Controls9.empty_escape_changed
#print axioms JsProof.Test262.DescriptorScripts.Controls9.two_values_ok
#print axioms JsProof.Test262.DescriptorScripts.Controls9.two_values_changed
#print axioms JsProof.Test262.DescriptorScripts.Controls9.ordinary_length_ok
#print axioms JsProof.Test262.DescriptorScripts.Controls9.ordinary_length_changed
#print axioms JsProof.Test262.DescriptorScripts.Controls9.non_enumerable_length_ok
#print axioms JsProof.Test262.DescriptorScripts.Controls9.non_enumerable_length_changed
#print axioms JsProof.Test262.DescriptorScripts.Controls9.escaped_capture_ok
#print axioms JsProof.Test262.DescriptorScripts.Controls9.escaped_capture_changed
#print axioms JsProof.Test262.DescriptorScripts.Controls9.escaped_write_ok
#print axioms JsProof.Test262.DescriptorScripts.Controls9.escaped_write_changed
#print axioms JsProof.Test262.DescriptorScripts.Controls9.escaped_extend_ok
#print axioms JsProof.Test262.DescriptorScripts.Controls9.escaped_extend_changed
#print axioms JsProof.Test262.DescriptorScripts.Controls9.field_getter_ok
#print axioms JsProof.Test262.DescriptorScripts.Controls9.field_getter_changed
#print axioms JsProof.Test262.DescriptorScripts.Controls9.child_getter_ok
#print axioms JsProof.Test262.DescriptorScripts.Controls9.child_getter_changed
#print axioms JsProof.Test262.DescriptorScripts.Controls9.child_setter_ok
#print axioms JsProof.Test262.DescriptorScripts.Controls9.child_setter_changed
#print axioms JsProof.Test262.DescriptorScripts.Controls9.hoisted_getter_ok
#print axioms JsProof.Test262.DescriptorScripts.Controls9.hoisted_getter_changed

end JsProof.Test262.DescriptorScripts.Controls9
