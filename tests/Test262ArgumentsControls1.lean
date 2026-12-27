import Test262Arguments
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ArgumentScripts.Controls1

private def checked (m : DescriptorScripts.Modes) (helper : Bool) (s : String) : Option Bool := do
  let .ok ts := SearchScripts.lexAll s | none
  let p ← parseProgram ts
  return check m helper p

theorem write_formal_ok : checked .sloppy false r#"(function(a) {
  a = 7;
  assert.sameValue(arguments[0], 7);
})(1);"# = some true := by kernel_rfl

theorem write_formal_changed : checked .sloppy false r#"(function(a) {
  a = 7;
  assert.sameValue(arguments[0], 1);
})(1);"# = some false := by kernel_rfl

theorem write_index_ok : checked .sloppy false r#"(function(a) {
  arguments[0] = 7;
  assert.sameValue(a, 7);
})(1);"# = some true := by kernel_rfl

theorem write_index_changed : checked .sloppy false r#"(function(a) {
  arguments[0] = 7;
  assert.sameValue(a, 1);
})(1);"# = some false := by kernel_rfl

theorem strict_formal_ok : checked .strict false r#"(function(a) {
  a = 7;
  assert.sameValue(arguments[0], 1);
})(1);"# = some true := by kernel_rfl

theorem strict_formal_changed : checked .strict false r#"(function(a) {
  a = 7;
  assert.sameValue(arguments[0], 7);
})(1);"# = some false := by kernel_rfl

theorem strict_index_ok : checked .strict false r#"(function(a) {
  arguments[0] = 7;
  assert.sameValue(a, 1);
})(1);"# = some true := by kernel_rfl

theorem strict_index_changed : checked .strict false r#"(function(a) {
  arguments[0] = 7;
  assert.sameValue(a, 7);
})(1);"# = some false := by kernel_rfl

theorem keep_mapping_ok : checked .sloppy false r#"(function(a) {
  Object.defineProperty(arguments, "0", {configurable: false}); a = 8;
  assert.sameValue(arguments[0], 8);
})(1);"# = some true := by kernel_rfl

theorem keep_mapping_changed : checked .sloppy false r#"(function(a) {
  Object.defineProperty(arguments, "0", {configurable: false}); a = 8;
  assert.sameValue(arguments[0], 1);
})(1);"# = some false := by kernel_rfl

theorem copy_value_ok : checked .sloppy false r#"(function(a) {
  a = 7; Object.defineProperty(arguments, "0", {writable: false}); a = 9;
  assert.sameValue(arguments[0], 7);
})(1);"# = some true := by kernel_rfl

theorem copy_value_changed : checked .sloppy false r#"(function(a) {
  a = 7; Object.defineProperty(arguments, "0", {writable: false}); a = 9;
  assert.sameValue(arguments[0], 9);
})(1);"# = some false := by kernel_rfl

theorem last_write_ok : checked .sloppy false r#"(function(a) {
  Object.defineProperty(arguments, "0", {value: 9, writable: false}); arguments[0] = 4;
  assert.sameValue(a, 9);
})(1);"# = some true := by kernel_rfl

theorem last_write_changed : checked .sloppy false r#"(function(a) {
  Object.defineProperty(arguments, "0", {value: 9, writable: false}); arguments[0] = 4;
  assert.sameValue(a, 4);
})(1);"# = some false := by kernel_rfl

theorem detached_ok : checked .sloppy false r#"(function(a) {
  Object.defineProperty(arguments, "0", {writable: false}); Object.defineProperty(arguments, "0", {writable: true, value: 9});
  assert.sameValue(a, 1);
})(1);"# = some true := by kernel_rfl

theorem detached_changed : checked .sloppy false r#"(function(a) {
  Object.defineProperty(arguments, "0", {writable: false}); Object.defineProperty(arguments, "0", {writable: true, value: 9});
  assert.sameValue(a, 9);
})(1);"# = some false := by kernel_rfl

theorem delete_recreate_ok : checked .both false r#"(function(a) {
  delete arguments[0]; arguments[0] = 9;
  assert.sameValue(a, 1);
})(1);"# = some true := by kernel_rfl

theorem delete_recreate_changed : checked .both false r#"(function(a) {
  delete arguments[0]; arguments[0] = 9;
  assert.sameValue(a, 9);
})(1);"# = some false := by kernel_rfl

theorem delete_formal_ok : checked .both false r#"(function(a) {
  delete arguments[0]; a = 4;
  assert.sameValue(arguments[0], undefined);
})(1);"# = some true := by kernel_rfl

theorem delete_formal_changed : checked .both false r#"(function(a) {
  delete arguments[0]; a = 4;
  assert.sameValue(arguments[0], 4);
})(1);"# = some false := by kernel_rfl

theorem descriptor_value_ok : checked .sloppy false r#"(function(a) {
  a = 8;
  assert.sameValue(Object.getOwnPropertyDescriptor(arguments, "0").value, 8);
})(1);"# = some true := by kernel_rfl

theorem descriptor_value_changed : checked .sloppy false r#"(function(a) {
  a = 8;
  assert.sameValue(Object.getOwnPropertyDescriptor(arguments, "0").value, 1);
})(1);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.ArgumentScripts.Controls1.write_formal_ok
#print axioms JsProof.Test262.ArgumentScripts.Controls1.write_formal_changed
#print axioms JsProof.Test262.ArgumentScripts.Controls1.write_index_ok
#print axioms JsProof.Test262.ArgumentScripts.Controls1.write_index_changed
#print axioms JsProof.Test262.ArgumentScripts.Controls1.strict_formal_ok
#print axioms JsProof.Test262.ArgumentScripts.Controls1.strict_formal_changed
#print axioms JsProof.Test262.ArgumentScripts.Controls1.strict_index_ok
#print axioms JsProof.Test262.ArgumentScripts.Controls1.strict_index_changed
#print axioms JsProof.Test262.ArgumentScripts.Controls1.keep_mapping_ok
#print axioms JsProof.Test262.ArgumentScripts.Controls1.keep_mapping_changed
#print axioms JsProof.Test262.ArgumentScripts.Controls1.copy_value_ok
#print axioms JsProof.Test262.ArgumentScripts.Controls1.copy_value_changed
#print axioms JsProof.Test262.ArgumentScripts.Controls1.last_write_ok
#print axioms JsProof.Test262.ArgumentScripts.Controls1.last_write_changed
#print axioms JsProof.Test262.ArgumentScripts.Controls1.detached_ok
#print axioms JsProof.Test262.ArgumentScripts.Controls1.detached_changed
#print axioms JsProof.Test262.ArgumentScripts.Controls1.delete_recreate_ok
#print axioms JsProof.Test262.ArgumentScripts.Controls1.delete_recreate_changed
#print axioms JsProof.Test262.ArgumentScripts.Controls1.delete_formal_ok
#print axioms JsProof.Test262.ArgumentScripts.Controls1.delete_formal_changed
#print axioms JsProof.Test262.ArgumentScripts.Controls1.descriptor_value_ok
#print axioms JsProof.Test262.ArgumentScripts.Controls1.descriptor_value_changed

end JsProof.Test262.ArgumentScripts.Controls1
