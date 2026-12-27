import Test262Descriptor
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DescriptorScripts.Controls4

private def checked (m : Modes) (helper : Bool) (s : String) : Option Bool := do
  let .ok ts := SearchScripts.lexAll s | none
  let some p := DescriptorScripts.parse ts | none
  return DescriptorScripts.check m helper p

theorem last_plain_ok : checked .both false r#"var obj = {}; Object.defineProperty(obj, 1e+20, {value: 4});
assert.sameValue(obj["100000000000000000000"], 4);"# = some true := by kernel_rfl

theorem last_plain_changed : checked .both false r#"var obj = {}; Object.defineProperty(obj, 1e+20, {value: 4});
assert.sameValue(obj["100000000000000000000"], undefined);"# = some false := by kernel_rfl

theorem first_exponent_ok : checked .both false r#"var obj = {}; Object.defineProperty(obj, 1e+21, {value: 4});
assert.sameValue(obj["1e+21"], 4);"# = some true := by kernel_rfl

theorem first_exponent_changed : checked .both false r#"var obj = {}; Object.defineProperty(obj, 1e+21, {value: 4});
assert.sameValue(obj["1e+21"], undefined);"# = some false := by kernel_rfl

theorem last_fraction_ok : checked .both false r#"var obj = {}; Object.defineProperty(obj, 0.000001, {value: true});
assert.sameValue(obj["0.000001"], true);"# = some true := by kernel_rfl

theorem last_fraction_changed : checked .both false r#"var obj = {}; Object.defineProperty(obj, 0.000001, {value: true});
assert.sameValue(obj["0.000001"], undefined);"# = some false := by kernel_rfl

theorem small_exponent_ok : checked .both false r#"var obj = {}; Object.defineProperty(obj, 1e-7, {value: true});
assert.sameValue(obj["1e-7"], true);"# = some true := by kernel_rfl

theorem small_exponent_changed : checked .both false r#"var obj = {}; Object.defineProperty(obj, 1e-7, {value: true});
assert.sameValue(obj["1e-7"], undefined);"# = some false := by kernel_rfl

theorem empty_join_ok : checked .both false r#"var obj = {}; Object.defineProperty(obj, [], {value: 8});
assert.sameValue(obj[""], 8);"# = some true := by kernel_rfl

theorem empty_join_changed : checked .both false r#"var obj = {}; Object.defineProperty(obj, [], {value: 8});
assert.sameValue(obj[""], undefined);"# = some false := by kernel_rfl

theorem array_key_ok : checked .both false r#"var obj = {}; Object.defineProperty(obj, [1, , null, 3], {value: 7});
assert.sameValue(obj["1,,,3"], 7);"# = some true := by kernel_rfl

theorem array_key_changed : checked .both false r#"var obj = {}; Object.defineProperty(obj, [1, , null, 3], {value: 7});
assert.sameValue(obj["1,,,3"], undefined);"# = some false := by kernel_rfl

theorem box_bool_ok : checked .both false r#"var obj = {}; var key = new Boolean(false); Object.defineProperty(obj, key, {value: 3});
assert.sameValue(obj["false"], 3);"# = some true := by kernel_rfl

theorem box_bool_changed : checked .both false r#"var obj = {}; var key = new Boolean(false); Object.defineProperty(obj, key, {value: 3});
assert.sameValue(obj["false"], undefined);"# = some false := by kernel_rfl

theorem box_numeric_ok : checked .both false r#"var obj = {}; var key = new Number(-5); Object.defineProperty(obj, key, {value: 7});
assert.sameValue(obj["-5"], 7);"# = some true := by kernel_rfl

theorem box_numeric_changed : checked .both false r#"var obj = {}; var key = new Number(-5); Object.defineProperty(obj, key, {value: 7});
assert.sameValue(obj["-5"], undefined);"# = some false := by kernel_rfl

theorem box_string_ok : checked .both false r#"var obj = {}; var key = new String("test"); Object.defineProperty(obj, key, {value: 17});
assert.sameValue(obj.test, 17);"# = some true := by kernel_rfl

theorem box_string_changed : checked .both false r#"var obj = {}; var key = new String("test"); Object.defineProperty(obj, key, {value: 17});
assert.sameValue(obj.test, undefined);"# = some false := by kernel_rfl

theorem box_length_ok : checked .both false r#"var obj = new String("abc"); var desc = Object.getOwnPropertyDescriptor(obj, "length");
assert.sameValue(desc.writable, false);"# = some true := by kernel_rfl

theorem box_length_changed : checked .both false r#"var obj = new String("abc"); var desc = Object.getOwnPropertyDescriptor(obj, "length");
assert.sameValue(desc.writable, true);"# = some false := by kernel_rfl

theorem text_unit_ok : checked .both false r#"var desc = Object.getOwnPropertyDescriptor("abc", "1");
assert.sameValue(desc.value, "b");"# = some true := by kernel_rfl

theorem text_unit_changed : checked .both false r#"var desc = Object.getOwnPropertyDescriptor("abc", "1");
assert.sameValue(desc.value, "c");"# = some false := by kernel_rfl

#print axioms JsProof.Test262.DescriptorScripts.Controls4.last_plain_ok
#print axioms JsProof.Test262.DescriptorScripts.Controls4.last_plain_changed
#print axioms JsProof.Test262.DescriptorScripts.Controls4.first_exponent_ok
#print axioms JsProof.Test262.DescriptorScripts.Controls4.first_exponent_changed
#print axioms JsProof.Test262.DescriptorScripts.Controls4.last_fraction_ok
#print axioms JsProof.Test262.DescriptorScripts.Controls4.last_fraction_changed
#print axioms JsProof.Test262.DescriptorScripts.Controls4.small_exponent_ok
#print axioms JsProof.Test262.DescriptorScripts.Controls4.small_exponent_changed
#print axioms JsProof.Test262.DescriptorScripts.Controls4.empty_join_ok
#print axioms JsProof.Test262.DescriptorScripts.Controls4.empty_join_changed
#print axioms JsProof.Test262.DescriptorScripts.Controls4.array_key_ok
#print axioms JsProof.Test262.DescriptorScripts.Controls4.array_key_changed
#print axioms JsProof.Test262.DescriptorScripts.Controls4.box_bool_ok
#print axioms JsProof.Test262.DescriptorScripts.Controls4.box_bool_changed
#print axioms JsProof.Test262.DescriptorScripts.Controls4.box_numeric_ok
#print axioms JsProof.Test262.DescriptorScripts.Controls4.box_numeric_changed
#print axioms JsProof.Test262.DescriptorScripts.Controls4.box_string_ok
#print axioms JsProof.Test262.DescriptorScripts.Controls4.box_string_changed
#print axioms JsProof.Test262.DescriptorScripts.Controls4.box_length_ok
#print axioms JsProof.Test262.DescriptorScripts.Controls4.box_length_changed
#print axioms JsProof.Test262.DescriptorScripts.Controls4.text_unit_ok
#print axioms JsProof.Test262.DescriptorScripts.Controls4.text_unit_changed

end JsProof.Test262.DescriptorScripts.Controls4
