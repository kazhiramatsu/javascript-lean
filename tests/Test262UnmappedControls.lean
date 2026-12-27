import Test262Unmapped
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.UnmappedScripts.Controls

private def checked (m : DescriptorScripts.Modes) (helper : Bool) (s : String) : Option Bool := do
  let .ok ts := SearchScripts.lexAll s | none
  let p ← parseProgram ts
  return check m helper p

theorem default_link_ok : checked .both false r#"var out;
function f(a, b = 0) {
  arguments[0] = 8; out = a;
}
f(1);
assert.sameValue(out, 1);"# = some true := by kernel_rfl

theorem default_link_changed : checked .both false r#"var out;
function f(a, b = 0) {
  arguments[0] = 8; out = a;
}
f(1);
assert.sameValue(out, 8);"# = some false := by kernel_rfl

theorem default_keeps_slots_ok : checked .both false r#"var out;
function f(a, b = 4) {
  assert.sameValue(arguments.length, 1); out = b;
}
f(1);
assert.sameValue(out, 4);"# = some true := by kernel_rfl

theorem default_keeps_slots_changed : checked .both false r#"var out;
function f(a, b = 4) {
  assert.sameValue(arguments.length, 1); out = b;
}
f(1);
assert.sameValue(out, undefined);"# = some false := by kernel_rfl

theorem default_supplied_ok : checked .both false r#"var out;
function f(a, b = 4) {
  arguments[1] = 7; out = b;
}
f(1, 3);
assert.sameValue(out, 3);"# = some true := by kernel_rfl

theorem default_supplied_changed : checked .both false r#"var out;
function f(a, b = 4) {
  arguments[1] = 7; out = b;
}
f(1, 3);
assert.sameValue(out, 7);"# = some false := by kernel_rfl

theorem default_explicit_ok : checked .both false r#"var out;
function f(a, b = 4) {
  assert.sameValue(arguments.length, 2); out = b;
}
f(1, undefined);
assert.sameValue(out, 4);"# = some true := by kernel_rfl

theorem default_explicit_changed : checked .both false r#"var out;
function f(a, b = 4) {
  assert.sameValue(arguments.length, 2); out = b;
}
f(1, undefined);
assert.sameValue(out, undefined);"# = some false := by kernel_rfl

theorem default_null_ok : checked .both false r#"var out;
function f(a, b = 4) {
  out = b;
}
f(1, null);
assert.sameValue(out, null);"# = some true := by kernel_rfl

theorem default_null_changed : checked .both false r#"var out;
function f(a, b = 4) {
  out = b;
}
f(1, null);
assert.sameValue(out, 4);"# = some false := by kernel_rfl

theorem destructured_link_ok : checked .both false r#"var out;
function f(a, [b]) {
  arguments[0] = 8; out = a;
}
f(1, []);
assert.sameValue(out, 1);"# = some true := by kernel_rfl

theorem destructured_link_changed : checked .both false r#"var out;
function f(a, [b]) {
  arguments[0] = 8; out = a;
}
f(1, []);
assert.sameValue(out, 8);"# = some false := by kernel_rfl

theorem first_element_ok : checked .both false r#"var out;
function f(a, [b]) {
  out = b;
}
f(1, [6, 7]);
assert.sameValue(out, 6);"# = some true := by kernel_rfl

theorem first_element_changed : checked .both false r#"var out;
function f(a, [b]) {
  out = b;
}
f(1, [6, 7]);
assert.sameValue(out, 7);"# = some false := by kernel_rfl

theorem absent_element_ok : checked .both false r#"var out;
function f(a, [b]) {
  out = b;
}
f(1, []);
assert.sameValue(out, undefined);"# = some true := by kernel_rfl

theorem absent_element_changed : checked .both false r#"var out;
function f(a, [b]) {
  out = b;
}
f(1, []);
assert.sameValue(out, 1);"# = some false := by kernel_rfl

theorem rest_link_ok : checked .both false r#"var out;
function f(a, ...b) {
  arguments[0] = 8; out = a;
}
f(1);
assert.sameValue(out, 1);"# = some true := by kernel_rfl

theorem rest_link_changed : checked .both false r#"var out;
function f(a, ...b) {
  arguments[0] = 8; out = a;
}
f(1);
assert.sameValue(out, 8);"# = some false := by kernel_rfl

theorem rest_tail_ok : checked .both false r#"var out;
function f(a, ...b) {
  arguments[1] = 7; assert.sameValue(b[0], 4); assert.sameValue(b.length, 2); out = a;
}
f(1, 4, 5);
assert.sameValue(out, 1);"# = some true := by kernel_rfl

theorem rest_tail_changed : checked .both false r#"var out;
function f(a, ...b) {
  arguments[1] = 7; assert.sameValue(b[0], 4); assert.sameValue(b.length, 2); out = a;
}
f(1, 4, 5);
assert.sameValue(out, 4);"# = some false := by kernel_rfl

theorem directive_ok : checked .both false r#"(function() { 'use strict'; assert.sameValue(arguments[0], 4); }(4));"# = some true := by kernel_rfl

theorem directive_changed : checked .both false r#"(function() { 'use strict'; assert.sameValue(arguments[0], 3); }(4));"# = some false := by kernel_rfl

theorem keep_binding_ok : checked .sloppy false r#"function f() { assert.sameValue(delete arguments, false); } f();"# = some true := by kernel_rfl

theorem keep_binding_changed : checked .sloppy false r#"function f() { assert.sameValue(delete arguments, true); } f();"# = some false := by kernel_rfl

#print axioms JsProof.Test262.UnmappedScripts.Controls.default_link_ok
#print axioms JsProof.Test262.UnmappedScripts.Controls.default_link_changed
#print axioms JsProof.Test262.UnmappedScripts.Controls.default_keeps_slots_ok
#print axioms JsProof.Test262.UnmappedScripts.Controls.default_keeps_slots_changed
#print axioms JsProof.Test262.UnmappedScripts.Controls.default_supplied_ok
#print axioms JsProof.Test262.UnmappedScripts.Controls.default_supplied_changed
#print axioms JsProof.Test262.UnmappedScripts.Controls.default_explicit_ok
#print axioms JsProof.Test262.UnmappedScripts.Controls.default_explicit_changed
#print axioms JsProof.Test262.UnmappedScripts.Controls.default_null_ok
#print axioms JsProof.Test262.UnmappedScripts.Controls.default_null_changed
#print axioms JsProof.Test262.UnmappedScripts.Controls.destructured_link_ok
#print axioms JsProof.Test262.UnmappedScripts.Controls.destructured_link_changed
#print axioms JsProof.Test262.UnmappedScripts.Controls.first_element_ok
#print axioms JsProof.Test262.UnmappedScripts.Controls.first_element_changed
#print axioms JsProof.Test262.UnmappedScripts.Controls.absent_element_ok
#print axioms JsProof.Test262.UnmappedScripts.Controls.absent_element_changed
#print axioms JsProof.Test262.UnmappedScripts.Controls.rest_link_ok
#print axioms JsProof.Test262.UnmappedScripts.Controls.rest_link_changed
#print axioms JsProof.Test262.UnmappedScripts.Controls.rest_tail_ok
#print axioms JsProof.Test262.UnmappedScripts.Controls.rest_tail_changed
#print axioms JsProof.Test262.UnmappedScripts.Controls.directive_ok
#print axioms JsProof.Test262.UnmappedScripts.Controls.directive_changed
#print axioms JsProof.Test262.UnmappedScripts.Controls.keep_binding_ok
#print axioms JsProof.Test262.UnmappedScripts.Controls.keep_binding_changed

end JsProof.Test262.UnmappedScripts.Controls
