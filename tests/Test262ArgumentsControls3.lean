import Test262Arguments
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ArgumentScripts.Controls3

private def checked (m : DescriptorScripts.Modes) (helper : Bool) (s : String) : Option Bool := do
  let .ok ts := SearchScripts.lexAll s | none
  let p ← parseProgram ts
  return check m helper p

theorem delete_locked_ok : checked .sloppy false r#"(function(a) {
  Object.defineProperty(arguments, "0", {configurable: false}); assert.sameValue(delete arguments[0], false);
  assert.sameValue(arguments[0], 1);
})(1);"# = some true := by kernel_rfl

theorem delete_locked_changed : checked .sloppy false r#"(function(a) {
  Object.defineProperty(arguments, "0", {configurable: false}); assert.sameValue(delete arguments[0], false);
  assert.sameValue(arguments[0], undefined);
})(1);"# = some false := by kernel_rfl

theorem delete_keeps_index_ok : checked .sloppy false r#"(function(a) {
  Object.defineProperty(arguments, "0", {configurable: false}); assert.sameValue(delete arguments[0], false); a = 4;
  assert.sameValue(arguments[0], 4);
})(1);"# = some true := by kernel_rfl

theorem delete_keeps_index_changed : checked .sloppy false r#"(function(a) {
  Object.defineProperty(arguments, "0", {configurable: false}); assert.sameValue(delete arguments[0], false); a = 4;
  assert.sameValue(arguments[0], 1);
})(1);"# = some false := by kernel_rfl

theorem delete_keeps_param_ok : checked .sloppy false r#"(function(a) {
  Object.defineProperty(arguments, "0", {configurable: false}); assert.sameValue(delete arguments[0], false); arguments[0] = 6;
  assert.sameValue(a, 6);
})(1);"# = some true := by kernel_rfl

theorem delete_keeps_param_changed : checked .sloppy false r#"(function(a) {
  Object.defineProperty(arguments, "0", {configurable: false}); assert.sameValue(delete arguments[0], false); arguments[0] = 6;
  assert.sameValue(a, 1);
})(1);"# = some false := by kernel_rfl

theorem strict_delete_keeps_param_ok : checked .sloppy false r#"(function(a) {
  Object.defineProperty(arguments, "0", {configurable: false}); var alias = arguments; assert.throws(TypeError, function() { "use strict"; delete alias[0]; }); arguments[0] = 5;
  assert.sameValue(a, 5);
})(1);"# = some true := by kernel_rfl

theorem strict_delete_keeps_param_changed : checked .sloppy false r#"(function(a) {
  Object.defineProperty(arguments, "0", {configurable: false}); var alias = arguments; assert.throws(TypeError, function() { "use strict"; delete alias[0]; }); arguments[0] = 5;
  assert.sameValue(a, 1);
})(1);"# = some false := by kernel_rfl

theorem strict_delete_keeps_slot_ok : checked .sloppy false r#"(function(a) {
  Object.defineProperty(arguments, "0", {configurable: false}); var alias = arguments; assert.throws(TypeError, function() { "use strict"; delete alias[0]; }); a = 2;
  assert.sameValue(arguments[0], 2);
})(1);"# = some true := by kernel_rfl

theorem strict_delete_keeps_slot_changed : checked .sloppy false r#"(function(a) {
  Object.defineProperty(arguments, "0", {configurable: false}); var alias = arguments; assert.throws(TypeError, function() { "use strict"; delete alias[0]; }); a = 2;
  assert.sameValue(arguments[0], 1);
})(1);"# = some false := by kernel_rfl

theorem arrow_keeps_param_ok : checked .sloppy false r#"(function(a) {
  Object.defineProperty(arguments, "0", {configurable: false}); assert.throws(TypeError, () => { "use strict"; delete arguments[0]; }); arguments[0] = 8;
  assert.sameValue(a, 8);
})(1);"# = some true := by kernel_rfl

theorem arrow_keeps_param_changed : checked .sloppy false r#"(function(a) {
  Object.defineProperty(arguments, "0", {configurable: false}); assert.throws(TypeError, () => { "use strict"; delete arguments[0]; }); arguments[0] = 8;
  assert.sameValue(a, 1);
})(1);"# = some false := by kernel_rfl

theorem arrow_delete_identity_ok : checked .both false r#"(function(a) {
  Object.defineProperty(arguments, "0", {configurable: false}); assert.throws(TypeError, () => { "use strict"; delete arguments[0]; });
  assert.sameValue(arguments[0], 1);
})(1);"# = some true := by kernel_rfl

theorem arrow_delete_identity_changed : checked .both false r#"(function(a) {
  Object.defineProperty(arguments, "0", {configurable: false}); assert.throws(TypeError, () => { "use strict"; delete arguments[0]; });
  assert.sameValue(arguments[0], undefined);
})(1);"# = some false := by kernel_rfl

theorem success_detaches_ok : checked .both false r#"(function(a) {
  assert.sameValue(delete arguments[0], true); arguments[0] = 8;
  assert.sameValue(a, 1);
})(1);"# = some true := by kernel_rfl

theorem success_detaches_changed : checked .both false r#"(function(a) {
  assert.sameValue(delete arguments[0], true); arguments[0] = 8;
  assert.sameValue(a, 8);
})(1);"# = some false := by kernel_rfl

theorem method_effect_ok : checked .both false r#"(function(a) {
  let calls = 0; Object.defineProperty(arguments, "0", {set(v) { calls += 1; }}); arguments[0] = 4; arguments[0] = 6;
  assert.sameValue(calls, 2);
})(1);"# = some true := by kernel_rfl

theorem method_effect_changed : checked .both false r#"(function(a) {
  let calls = 0; Object.defineProperty(arguments, "0", {set(v) { calls += 1; }}); arguments[0] = 4; arguments[0] = 6;
  assert.sameValue(calls, 1);
})(1);"# = some false := by kernel_rfl

theorem arrow_detaches_ok : checked .both false r#"(function(a) {
  Object.defineProperty(arguments, "0", {get: () => 7}); a = 6;
  assert.sameValue(arguments[0], 7);
})(1);"# = some true := by kernel_rfl

theorem arrow_detaches_changed : checked .both false r#"(function(a) {
  Object.defineProperty(arguments, "0", {get: () => 7}); a = 6;
  assert.sameValue(arguments[0], 6);
})(1);"# = some false := by kernel_rfl

theorem define_locked_ok : checked .sloppy false r#"(function(a) {
  Object.defineProperty(arguments, "0", {configurable: false}); assert.throws(TypeError, () => { Object.defineProperty(arguments, "0", {configurable: true}); }); a = 8;
  assert.sameValue(arguments[0], 8);
})(1);"# = some true := by kernel_rfl

theorem define_locked_changed : checked .sloppy false r#"(function(a) {
  Object.defineProperty(arguments, "0", {configurable: false}); assert.throws(TypeError, () => { Object.defineProperty(arguments, "0", {configurable: true}); }); a = 8;
  assert.sameValue(arguments[0], 1);
})(1);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.ArgumentScripts.Controls3.delete_locked_ok
#print axioms JsProof.Test262.ArgumentScripts.Controls3.delete_locked_changed
#print axioms JsProof.Test262.ArgumentScripts.Controls3.delete_keeps_index_ok
#print axioms JsProof.Test262.ArgumentScripts.Controls3.delete_keeps_index_changed
#print axioms JsProof.Test262.ArgumentScripts.Controls3.delete_keeps_param_ok
#print axioms JsProof.Test262.ArgumentScripts.Controls3.delete_keeps_param_changed
#print axioms JsProof.Test262.ArgumentScripts.Controls3.strict_delete_keeps_param_ok
#print axioms JsProof.Test262.ArgumentScripts.Controls3.strict_delete_keeps_param_changed
#print axioms JsProof.Test262.ArgumentScripts.Controls3.strict_delete_keeps_slot_ok
#print axioms JsProof.Test262.ArgumentScripts.Controls3.strict_delete_keeps_slot_changed
#print axioms JsProof.Test262.ArgumentScripts.Controls3.arrow_keeps_param_ok
#print axioms JsProof.Test262.ArgumentScripts.Controls3.arrow_keeps_param_changed
#print axioms JsProof.Test262.ArgumentScripts.Controls3.arrow_delete_identity_ok
#print axioms JsProof.Test262.ArgumentScripts.Controls3.arrow_delete_identity_changed
#print axioms JsProof.Test262.ArgumentScripts.Controls3.success_detaches_ok
#print axioms JsProof.Test262.ArgumentScripts.Controls3.success_detaches_changed
#print axioms JsProof.Test262.ArgumentScripts.Controls3.method_effect_ok
#print axioms JsProof.Test262.ArgumentScripts.Controls3.method_effect_changed
#print axioms JsProof.Test262.ArgumentScripts.Controls3.arrow_detaches_ok
#print axioms JsProof.Test262.ArgumentScripts.Controls3.arrow_detaches_changed
#print axioms JsProof.Test262.ArgumentScripts.Controls3.define_locked_ok
#print axioms JsProof.Test262.ArgumentScripts.Controls3.define_locked_changed

end JsProof.Test262.ArgumentScripts.Controls3
