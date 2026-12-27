import Test262Descriptor
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DescriptorScripts.Controls5

private def checked (m : Modes) (helper : Bool) (s : String) : Option Bool := do
  let .ok ts := SearchScripts.lexAll s | none
  let some p := DescriptorScripts.parse ts | none
  return DescriptorScripts.check m helper p

theorem primitive_length_ok : checked .both false r#"var desc = Object.getOwnPropertyDescriptor("abc", "length");
assert.sameValue(desc.value, 3);"# = some true := by kernel_rfl

theorem primitive_length_changed : checked .both false r#"var desc = Object.getOwnPropertyDescriptor("abc", "length");
assert.sameValue(desc.value, 4);"# = some false := by kernel_rfl

theorem symbol_own_ok : checked .both false r#"var desc = Object.getOwnPropertyDescriptor(Symbol("s"), "description");
assert.sameValue(desc, undefined);"# = some true := by kernel_rfl

theorem symbol_own_changed : checked .both false r#"var desc = Object.getOwnPropertyDescriptor(Symbol("s"), "description");
assert.sameValue(desc, null);"# = some false := by kernel_rfl

theorem two_thousand_ok : checked .both false r#"var obj = []; Object.defineProperty(obj, "length", {value: "  02.e+3 "});
assert.sameValue(obj.length, 2000);"# = some true := by kernel_rfl

theorem two_thousand_changed : checked .both false r#"var obj = []; Object.defineProperty(obj, "length", {value: "  02.e+3 "});
assert.sameValue(obj.length, 2);"# = some false := by kernel_rfl

theorem unsigned_hex_ok : checked .both false r#"var obj = []; Object.defineProperty(obj, "length", {value: "0x2a"});
assert.sameValue(obj.length, 42);"# = some true := by kernel_rfl

theorem unsigned_hex_changed : checked .both false r#"var obj = []; Object.defineProperty(obj, "length", {value: "0x2a"});
assert.sameValue(obj.length, 0);"# = some false := by kernel_rfl

theorem signed_hex_ok : checked .both false r#"var obj = [0]; assert.throws(RangeError, function() { Object.defineProperty(obj, "length", {value: "+0xff"}); });
assert.sameValue(obj.length, 1);"# = some true := by kernel_rfl

theorem signed_hex_changed : checked .both false r#"var obj = [0]; assert.throws(RangeError, function() { Object.defineProperty(obj, "length", {value: "+0xff"}); });
assert.sameValue(obj.length, 255);"# = some false := by kernel_rfl

theorem boxed_length_ok : checked .both false r#"var obj = []; Object.defineProperty(obj, "length", {value: new Number(19)});
assert.sameValue(obj.length, 19);"# = some true := by kernel_rfl

theorem boxed_length_changed : checked .both false r#"var obj = []; Object.defineProperty(obj, "length", {value: new Number(19)});
assert.sameValue(obj.length, 0);"# = some false := by kernel_rfl

theorem single_join_ok : checked .both false r#"var obj = []; Object.defineProperty(obj, "length", {value: ["0b101"]});
assert.sameValue(obj.length, 5);"# = some true := by kernel_rfl

theorem single_join_changed : checked .both false r#"var obj = []; Object.defineProperty(obj, "length", {value: ["0b101"]});
assert.sameValue(obj.length, 0);"# = some false := by kernel_rfl

theorem error_own_ok : checked .both false r#"var obj = new Error("bad"); var desc = Object.getOwnPropertyDescriptor(obj, "message");
assert.sameValue(desc.enumerable, false);"# = some true := by kernel_rfl

theorem error_own_changed : checked .both false r#"var obj = new Error("bad"); var desc = Object.getOwnPropertyDescriptor(obj, "message");
assert.sameValue(desc.enumerable, true);"# = some false := by kernel_rfl

theorem error_name_ok : checked .both false r#"var obj = new Error("bad");
assert.sameValue(obj.name, "Error");"# = some true := by kernel_rfl

theorem error_name_changed : checked .both false r#"var obj = new Error("bad");
assert.sameValue(obj.name, "bad");"# = some false := by kernel_rfl

theorem inherited_length_ok : checked .both false r#"var items = [1, 2]; var obj = Object.create(items);
assert.sameValue(obj.length, 2);"# = some true := by kernel_rfl

theorem inherited_length_changed : checked .both false r#"var items = [1, 2]; var obj = Object.create(items);
assert.sameValue(obj.length, 0);"# = some false := by kernel_rfl

theorem string_descriptor_ok : checked .both false r#"var obj = {}; assert.throws(TypeError, function() { Object.defineProperties(obj, "bad"); });
assert.sameValue(obj.hasOwnProperty("0"), false);"# = some true := by kernel_rfl

theorem string_descriptor_changed : checked .both false r#"var obj = {}; assert.throws(TypeError, function() { Object.defineProperties(obj, "bad"); });
assert.sameValue(obj.hasOwnProperty("0"), true);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.DescriptorScripts.Controls5.primitive_length_ok
#print axioms JsProof.Test262.DescriptorScripts.Controls5.primitive_length_changed
#print axioms JsProof.Test262.DescriptorScripts.Controls5.symbol_own_ok
#print axioms JsProof.Test262.DescriptorScripts.Controls5.symbol_own_changed
#print axioms JsProof.Test262.DescriptorScripts.Controls5.two_thousand_ok
#print axioms JsProof.Test262.DescriptorScripts.Controls5.two_thousand_changed
#print axioms JsProof.Test262.DescriptorScripts.Controls5.unsigned_hex_ok
#print axioms JsProof.Test262.DescriptorScripts.Controls5.unsigned_hex_changed
#print axioms JsProof.Test262.DescriptorScripts.Controls5.signed_hex_ok
#print axioms JsProof.Test262.DescriptorScripts.Controls5.signed_hex_changed
#print axioms JsProof.Test262.DescriptorScripts.Controls5.boxed_length_ok
#print axioms JsProof.Test262.DescriptorScripts.Controls5.boxed_length_changed
#print axioms JsProof.Test262.DescriptorScripts.Controls5.single_join_ok
#print axioms JsProof.Test262.DescriptorScripts.Controls5.single_join_changed
#print axioms JsProof.Test262.DescriptorScripts.Controls5.error_own_ok
#print axioms JsProof.Test262.DescriptorScripts.Controls5.error_own_changed
#print axioms JsProof.Test262.DescriptorScripts.Controls5.error_name_ok
#print axioms JsProof.Test262.DescriptorScripts.Controls5.error_name_changed
#print axioms JsProof.Test262.DescriptorScripts.Controls5.inherited_length_ok
#print axioms JsProof.Test262.DescriptorScripts.Controls5.inherited_length_changed
#print axioms JsProof.Test262.DescriptorScripts.Controls5.string_descriptor_ok
#print axioms JsProof.Test262.DescriptorScripts.Controls5.string_descriptor_changed

end JsProof.Test262.DescriptorScripts.Controls5
