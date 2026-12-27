import Test262Arguments
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ArgumentScripts.Controls2

private def checked (m : DescriptorScripts.Modes) (helper : Bool) (s : String) : Option Bool := do
  let .ok ts := SearchScripts.lexAll s | none
  let p ← parseProgram ts
  return check m helper p

theorem absent_ok : checked .both false r#"(function(a) {
  a = 7;
  assert.sameValue(arguments[0], undefined);
})();"# = some true := by kernel_rfl

theorem absent_changed : checked .both false r#"(function(a) {
  a = 7;
  assert.sameValue(arguments[0], 7);
})();"# = some false := by kernel_rfl

theorem surplus_ok : checked .both false r#"(function(a) {
  a = 7;
  assert.sameValue(arguments[1], 2);
})(1, 2);"# = some true := by kernel_rfl

theorem surplus_changed : checked .both false r#"(function(a) {
  a = 7;
  assert.sameValue(arguments[1], 7);
})(1, 2);"# = some false := by kernel_rfl

theorem two_indices_ok : checked .sloppy false r#"(function(a, b) {
  arguments[1] = 8;
  assert.sameValue(b, 8);
})(1, 2);"# = some true := by kernel_rfl

theorem two_indices_changed : checked .sloppy false r#"(function(a, b) {
  arguments[1] = 8;
  assert.sameValue(b, 2);
})(1, 2);"# = some false := by kernel_rfl

theorem independent_ok : checked .both false r#"(function(a, b) {
  arguments[1] = 8;
  assert.sameValue(a, 1);
})(1, 2);"# = some true := by kernel_rfl

theorem independent_changed : checked .both false r#"(function(a, b) {
  arguments[1] = 8;
  assert.sameValue(a, 8);
})(1, 2);"# = some false := by kernel_rfl

theorem getter_ok : checked .both false r#"(function(a) {
  Object.defineProperty(arguments, "0", {get: function() { return 7; }}); a = 9;
  assert.sameValue(arguments[0], 7);
})(1);"# = some true := by kernel_rfl

theorem getter_changed : checked .both false r#"(function(a) {
  Object.defineProperty(arguments, "0", {get: function() { return 7; }}); a = 9;
  assert.sameValue(arguments[0], 9);
})(1);"# = some false := by kernel_rfl

theorem setter_ok : checked .both false r#"(function(a) {
  Object.defineProperty(arguments, "0", {set: function(v) { this.saved = v; }}); arguments[0] = 8;
  assert.sameValue(arguments.saved, 8);
})(1);"# = some true := by kernel_rfl

theorem setter_changed : checked .both false r#"(function(a) {
  Object.defineProperty(arguments, "0", {set: function(v) { this.saved = v; }}); arguments[0] = 8;
  assert.sameValue(arguments.saved, 1);
})(1);"# = some false := by kernel_rfl

theorem accessor_detach_ok : checked .both false r#"(function(a) {
  Object.defineProperty(arguments, "0", {set: function(v) { this.saved = v; }}); arguments[0] = 8;
  assert.sameValue(a, 1);
})(1);"# = some true := by kernel_rfl

theorem accessor_detach_changed : checked .both false r#"(function(a) {
  Object.defineProperty(arguments, "0", {set: function(v) { this.saved = v; }}); arguments[0] = 8;
  assert.sameValue(a, 8);
})(1);"# = some false := by kernel_rfl

theorem probe_restore_ok : checked .both true r#"(function(a) {
  verifyWritable(arguments, "0");
  assert.sameValue(a, 1);
})(1);"# = some true := by kernel_rfl

theorem probe_restore_changed : checked .both true r#"(function(a) {
  verifyWritable(arguments, "0");
  assert.sameValue(a, 9);
})(1);"# = some false := by kernel_rfl

theorem probe_delete_ok : checked .both true r#"(function(a) {
  verifyConfigurable(arguments, "0"); a = 3;
  assert.sameValue(arguments[0], undefined);
})(1);"# = some true := by kernel_rfl

theorem probe_delete_changed : checked .both true r#"(function(a) {
  verifyConfigurable(arguments, "0"); a = 3;
  assert.sameValue(arguments[0], 3);
})(1);"# = some false := by kernel_rfl

theorem verify_full_ok : checked .both true r#"(function(a) {
  verifyProperty(arguments, "0", {value: 1, writable: true, enumerable: true, configurable: true}); arguments[0] = 8;
  assert.sameValue(a, 1);
})(1);"# = some true := by kernel_rfl

theorem verify_full_changed : checked .both true r#"(function(a) {
  verifyProperty(arguments, "0", {value: 1, writable: true, enumerable: true, configurable: true}); arguments[0] = 8;
  assert.sameValue(a, 8);
})(1);"# = some false := by kernel_rfl

theorem verify_enum_ok : checked .sloppy true r#"(function(a) {
  verifyEnumerable(arguments, "0"); a = 3;
  assert.sameValue(arguments[0], 3);
})(1);"# = some true := by kernel_rfl

theorem verify_enum_changed : checked .sloppy true r#"(function(a) {
  verifyEnumerable(arguments, "0"); a = 3;
  assert.sameValue(arguments[0], 1);
})(1);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.ArgumentScripts.Controls2.absent_ok
#print axioms JsProof.Test262.ArgumentScripts.Controls2.absent_changed
#print axioms JsProof.Test262.ArgumentScripts.Controls2.surplus_ok
#print axioms JsProof.Test262.ArgumentScripts.Controls2.surplus_changed
#print axioms JsProof.Test262.ArgumentScripts.Controls2.two_indices_ok
#print axioms JsProof.Test262.ArgumentScripts.Controls2.two_indices_changed
#print axioms JsProof.Test262.ArgumentScripts.Controls2.independent_ok
#print axioms JsProof.Test262.ArgumentScripts.Controls2.independent_changed
#print axioms JsProof.Test262.ArgumentScripts.Controls2.getter_ok
#print axioms JsProof.Test262.ArgumentScripts.Controls2.getter_changed
#print axioms JsProof.Test262.ArgumentScripts.Controls2.setter_ok
#print axioms JsProof.Test262.ArgumentScripts.Controls2.setter_changed
#print axioms JsProof.Test262.ArgumentScripts.Controls2.accessor_detach_ok
#print axioms JsProof.Test262.ArgumentScripts.Controls2.accessor_detach_changed
#print axioms JsProof.Test262.ArgumentScripts.Controls2.probe_restore_ok
#print axioms JsProof.Test262.ArgumentScripts.Controls2.probe_restore_changed
#print axioms JsProof.Test262.ArgumentScripts.Controls2.probe_delete_ok
#print axioms JsProof.Test262.ArgumentScripts.Controls2.probe_delete_changed
#print axioms JsProof.Test262.ArgumentScripts.Controls2.verify_full_ok
#print axioms JsProof.Test262.ArgumentScripts.Controls2.verify_full_changed
#print axioms JsProof.Test262.ArgumentScripts.Controls2.verify_enum_ok
#print axioms JsProof.Test262.ArgumentScripts.Controls2.verify_enum_changed

end JsProof.Test262.ArgumentScripts.Controls2
