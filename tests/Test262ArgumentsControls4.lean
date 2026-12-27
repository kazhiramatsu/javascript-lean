import Test262Arguments
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ArgumentScripts.Controls4

private def checked (m : DescriptorScripts.Modes) (helper : Bool) (s : String) : Option Bool := do
  let .ok ts := SearchScripts.lexAll s | none
  let p ← parseProgram ts
  return check m helper p

theorem poison_identity_ok : checked .strict false r#"(function(a) {
  var desc = Object.getOwnPropertyDescriptor(arguments, "callee");
  assert.sameValue(desc.get === desc.set, true);
})(1);"# = some true := by kernel_rfl

theorem poison_identity_changed : checked .strict false r#"(function(a) {
  var desc = Object.getOwnPropertyDescriptor(arguments, "callee");
  assert.sameValue(desc.get === desc.set, false);
})(1);"# = some false := by kernel_rfl

theorem poison_type_ok : checked .strict false r#"(function(a) {
  var desc = Object.getOwnPropertyDescriptor(arguments, "callee");
  assert.sameValue(typeof desc.get, "function");
})(1);"# = some true := by kernel_rfl

theorem poison_type_changed : checked .strict false r#"(function(a) {
  var desc = Object.getOwnPropertyDescriptor(arguments, "callee");
  assert.sameValue(typeof desc.get, "undefined");
})(1);"# = some false := by kernel_rfl

theorem poison_hidden_ok : checked .strict false r#"(function(a) {
  var desc = Object.getOwnPropertyDescriptor(arguments, "callee");
  assert.sameValue(desc.enumerable, false);
})(1);"# = some true := by kernel_rfl

theorem poison_hidden_changed : checked .strict false r#"(function(a) {
  var desc = Object.getOwnPropertyDescriptor(arguments, "callee");
  assert.sameValue(desc.enumerable, true);
})(1);"# = some false := by kernel_rfl

theorem poison_sealed_ok : checked .strict false r#"(function(a) {
  var desc = Object.getOwnPropertyDescriptor(arguments, "callee");
  assert.sameValue(desc.configurable, false);
})(1);"# = some true := by kernel_rfl

theorem poison_sealed_changed : checked .strict false r#"(function(a) {
  var desc = Object.getOwnPropertyDescriptor(arguments, "callee");
  assert.sameValue(desc.configurable, true);
})(1);"# = some false := by kernel_rfl

theorem ordinary_type_ok : checked .sloppy false r#"(function(a) {
  var desc = Object.getOwnPropertyDescriptor(arguments, "callee");
  assert.sameValue(typeof desc.value, "function");
})(1);"# = some true := by kernel_rfl

theorem ordinary_type_changed : checked .sloppy false r#"(function(a) {
  var desc = Object.getOwnPropertyDescriptor(arguments, "callee");
  assert.sameValue(typeof desc.value, "undefined");
})(1);"# = some false := by kernel_rfl

theorem ordinary_data_ok : checked .sloppy false r#"(function(a) {
  var desc = Object.getOwnPropertyDescriptor(arguments, "callee");
  assert.sameValue(desc.writable, true);
})(1);"# = some true := by kernel_rfl

theorem ordinary_data_changed : checked .sloppy false r#"(function(a) {
  var desc = Object.getOwnPropertyDescriptor(arguments, "callee");
  assert.sameValue(desc.writable, false);
})(1);"# = some false := by kernel_rfl

theorem callee_differs_ok : checked .sloppy false r#"(function(a) {
  var desc = Object.getOwnPropertyDescriptor(arguments, "callee");
  assert.sameValue(desc.value === [][Symbol.iterator], false);
})(1);"# = some true := by kernel_rfl

theorem callee_differs_changed : checked .sloppy false r#"(function(a) {
  var desc = Object.getOwnPropertyDescriptor(arguments, "callee");
  assert.sameValue(desc.value === [][Symbol.iterator], true);
})(1);"# = some false := by kernel_rfl

theorem iterator_identity_ok : checked .both false r#"(function(a) {
  assert.sameValue(arguments[Symbol.iterator] === [][Symbol.iterator], true);
})(1);"# = some true := by kernel_rfl

theorem iterator_identity_changed : checked .both false r#"(function(a) {
  assert.sameValue(arguments[Symbol.iterator] === [][Symbol.iterator], false);
})(1);"# = some false := by kernel_rfl

theorem iterator_flags_ok : checked .both false r#"(function(a) {
  var item = Object.getOwnPropertyDescriptor(arguments, Symbol.iterator);
  assert.sameValue(item.enumerable, false);
})(1);"# = some true := by kernel_rfl

theorem iterator_flags_changed : checked .both false r#"(function(a) {
  var item = Object.getOwnPropertyDescriptor(arguments, Symbol.iterator);
  assert.sameValue(item.enumerable, true);
})(1);"# = some false := by kernel_rfl

theorem iterator_erased_ok : checked .both true r#"(function(a) {
  verifyProperty(arguments, Symbol.iterator, {value: [][Symbol.iterator], writable: true, enumerable: false, configurable: true});
  assert.sameValue(arguments[Symbol.iterator], undefined);
})(1);"# = some true := by kernel_rfl

theorem iterator_erased_changed : checked .both true r#"(function(a) {
  verifyProperty(arguments, Symbol.iterator, {value: [][Symbol.iterator], writable: true, enumerable: false, configurable: true});
  assert.sameValue(arguments[Symbol.iterator], [][Symbol.iterator]);
})(1);"# = some false := by kernel_rfl

theorem caller_absent_ok : checked .both false r#"(function(a) {
  assert.sameValue(Object.getOwnPropertyDescriptor(arguments, 'caller'), undefined);
})(1);"# = some true := by kernel_rfl

theorem caller_absent_changed : checked .both false r#"(function(a) {
  assert.sameValue(Object.getOwnPropertyDescriptor(arguments, 'caller'), 1);
})(1);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.ArgumentScripts.Controls4.poison_identity_ok
#print axioms JsProof.Test262.ArgumentScripts.Controls4.poison_identity_changed
#print axioms JsProof.Test262.ArgumentScripts.Controls4.poison_type_ok
#print axioms JsProof.Test262.ArgumentScripts.Controls4.poison_type_changed
#print axioms JsProof.Test262.ArgumentScripts.Controls4.poison_hidden_ok
#print axioms JsProof.Test262.ArgumentScripts.Controls4.poison_hidden_changed
#print axioms JsProof.Test262.ArgumentScripts.Controls4.poison_sealed_ok
#print axioms JsProof.Test262.ArgumentScripts.Controls4.poison_sealed_changed
#print axioms JsProof.Test262.ArgumentScripts.Controls4.ordinary_type_ok
#print axioms JsProof.Test262.ArgumentScripts.Controls4.ordinary_type_changed
#print axioms JsProof.Test262.ArgumentScripts.Controls4.ordinary_data_ok
#print axioms JsProof.Test262.ArgumentScripts.Controls4.ordinary_data_changed
#print axioms JsProof.Test262.ArgumentScripts.Controls4.callee_differs_ok
#print axioms JsProof.Test262.ArgumentScripts.Controls4.callee_differs_changed
#print axioms JsProof.Test262.ArgumentScripts.Controls4.iterator_identity_ok
#print axioms JsProof.Test262.ArgumentScripts.Controls4.iterator_identity_changed
#print axioms JsProof.Test262.ArgumentScripts.Controls4.iterator_flags_ok
#print axioms JsProof.Test262.ArgumentScripts.Controls4.iterator_flags_changed
#print axioms JsProof.Test262.ArgumentScripts.Controls4.iterator_erased_ok
#print axioms JsProof.Test262.ArgumentScripts.Controls4.iterator_erased_changed
#print axioms JsProof.Test262.ArgumentScripts.Controls4.caller_absent_ok
#print axioms JsProof.Test262.ArgumentScripts.Controls4.caller_absent_changed

end JsProof.Test262.ArgumentScripts.Controls4
