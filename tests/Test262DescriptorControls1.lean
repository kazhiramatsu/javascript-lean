import Test262Descriptor
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DescriptorScripts.Controls1

private def checked (m : Modes) (helper : Bool) (s : String) : Option Bool := do
  let .ok ts := SearchScripts.lexAll s | none
  let some p := DescriptorScripts.parse ts | none
  return DescriptorScripts.check m helper p

theorem nan_ok : checked .both false r#"var obj = {}; Object.defineProperty(obj, "a", { value: NaN }); Object.defineProperty(obj, "a", { value: NaN });
assert.sameValue(obj.a, NaN);"# = some true := by kernel_rfl

theorem nan_changed : checked .both false r#"var obj = {}; Object.defineProperty(obj, "a", { value: NaN }); Object.defineProperty(obj, "a", { value: NaN });
assert.sameValue(obj.a, 0);"# = some false := by kernel_rfl

theorem signed_zero_ok : checked .both false r#"var obj = {}; Object.defineProperty(obj, "a", { value: 0 });
assert.sameValue(Reflect.defineProperty(obj, "a", {value: -0}), false);"# = some true := by kernel_rfl

theorem signed_zero_changed : checked .both false r#"var obj = {}; Object.defineProperty(obj, "a", { value: 0 });
assert.sameValue(Reflect.defineProperty(obj, "a", {value: -0}), true);"# = some false := by kernel_rfl

theorem missing_keeps_ok : checked .both false r#"var obj = {a: 1}; Object.defineProperty(obj, "a", {enumerable: false});
assert.sameValue(Object.getOwnPropertyDescriptor(obj,"a").writable, true);"# = some true := by kernel_rfl

theorem missing_keeps_changed : checked .both false r#"var obj = {a: 1}; Object.defineProperty(obj, "a", {enumerable: false});
assert.sameValue(Object.getOwnPropertyDescriptor(obj,"a").writable, false);"# = some false := by kernel_rfl

theorem explicit_undef_ok : checked .both false r#"var obj = {}; var f = function() {return 3;}; Object.defineProperty(obj,"x",{get:f, configurable:true}); Object.defineProperty(obj,"x",{get:undefined});
assert.sameValue(obj.x, undefined);"# = some true := by kernel_rfl

theorem explicit_undef_changed : checked .both false r#"var obj = {}; var f = function() {return 3;}; Object.defineProperty(obj,"x",{get:f, configurable:true}); Object.defineProperty(obj,"x",{get:undefined});
assert.sameValue(obj.x, 3);"# = some false := by kernel_rfl

theorem change_kind_ok : checked .both false r#"var obj = {x:3}; var f = function(){return 4;}; Object.defineProperty(obj,"x",{get:f}); var d = Object.getOwnPropertyDescriptor(obj,"x");
assert.sameValue(d.hasOwnProperty("value"), false);"# = some true := by kernel_rfl

theorem change_kind_changed : checked .both false r#"var obj = {x:3}; var f = function(){return 4;}; Object.defineProperty(obj,"x",{get:f}); var d = Object.getOwnPropertyDescriptor(obj,"x");
assert.sameValue(d.hasOwnProperty("value"), true);"# = some false := by kernel_rfl

theorem identity_ok : checked .both false r#"var obj = {}; var f = function() {}; Object.defineProperty(obj,"x",{get:f}); var d = Object.getOwnPropertyDescriptor(obj,"x");
assert.sameValue(d.get, f);"# = some true := by kernel_rfl

theorem identity_changed : checked .both false r#"var obj = {}; var f = function() {}; Object.defineProperty(obj,"x",{get:f}); var d = Object.getOwnPropertyDescriptor(obj,"x");
assert.sameValue(d.get, function(){});"# = some false := by kernel_rfl

theorem setter_ok : checked .both false r#"var obj = {}; var data = 1; Object.defineProperty(obj,"x",{set:function(value){data=value;}}); obj.x = 7;
assert.sameValue(data, 7);"# = some true := by kernel_rfl

theorem setter_changed : checked .both false r#"var obj = {}; var data = 1; Object.defineProperty(obj,"x",{set:function(value){data=value;}}); obj.x = 7;
assert.sameValue(data, 1);"# = some false := by kernel_rfl

theorem setter_property_ok : checked .both false r#"var obj = {}; Object.defineProperty(obj,"x",{set:function(value){obj.y=value;},get:function(){return obj.y;}}); obj.x=3;
assert.sameValue(obj.x, 3);"# = some true := by kernel_rfl

theorem setter_property_changed : checked .both false r#"var obj = {}; Object.defineProperty(obj,"x",{set:function(value){obj.y=value;},get:function(){return obj.y;}}); obj.x=3;
assert.sameValue(obj.x, undefined);"# = some false := by kernel_rfl

theorem hoisting_ok : checked .both false r#"var obj = {}; Object.defineProperty(obj,"x",{value: data}); var data = 5;
assert.sameValue(obj.x, undefined);"# = some true := by kernel_rfl

theorem hoisting_changed : checked .both false r#"var obj = {}; Object.defineProperty(obj,"x",{value: data}); var data = 5;
assert.sameValue(obj.x, 5);"# = some false := by kernel_rfl

theorem before_writes_ok : checked .both false r#"var obj={}; assert.throws(TypeError, function(){ Object.defineProperties(obj, {a:{value:1}, b:{get:2}}); });
assert.sameValue(obj.hasOwnProperty("a"), false);"# = some true := by kernel_rfl

theorem before_writes_changed : checked .both false r#"var obj={}; assert.throws(TypeError, function(){ Object.defineProperties(obj, {a:{value:1}, b:{get:2}}); });
assert.sameValue(obj.hasOwnProperty("a"), true);"# = some false := by kernel_rfl

theorem prefix_writes_ok : checked .both false r#"var obj={}; Object.defineProperty(obj,"b",{value:1}); assert.throws(TypeError, function(){ Object.defineProperties(obj, {a:{value:7}, b:{value:4}}); });
assert.sameValue(obj.a, 7);"# = some true := by kernel_rfl

theorem prefix_writes_changed : checked .both false r#"var obj={}; Object.defineProperty(obj,"b",{value:1}); assert.throws(TypeError, function(){ Object.defineProperties(obj, {a:{value:7}, b:{value:4}}); });
assert.sameValue(obj.a, undefined);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.DescriptorScripts.Controls1.nan_ok
#print axioms JsProof.Test262.DescriptorScripts.Controls1.nan_changed
#print axioms JsProof.Test262.DescriptorScripts.Controls1.signed_zero_ok
#print axioms JsProof.Test262.DescriptorScripts.Controls1.signed_zero_changed
#print axioms JsProof.Test262.DescriptorScripts.Controls1.missing_keeps_ok
#print axioms JsProof.Test262.DescriptorScripts.Controls1.missing_keeps_changed
#print axioms JsProof.Test262.DescriptorScripts.Controls1.explicit_undef_ok
#print axioms JsProof.Test262.DescriptorScripts.Controls1.explicit_undef_changed
#print axioms JsProof.Test262.DescriptorScripts.Controls1.change_kind_ok
#print axioms JsProof.Test262.DescriptorScripts.Controls1.change_kind_changed
#print axioms JsProof.Test262.DescriptorScripts.Controls1.identity_ok
#print axioms JsProof.Test262.DescriptorScripts.Controls1.identity_changed
#print axioms JsProof.Test262.DescriptorScripts.Controls1.setter_ok
#print axioms JsProof.Test262.DescriptorScripts.Controls1.setter_changed
#print axioms JsProof.Test262.DescriptorScripts.Controls1.setter_property_ok
#print axioms JsProof.Test262.DescriptorScripts.Controls1.setter_property_changed
#print axioms JsProof.Test262.DescriptorScripts.Controls1.hoisting_ok
#print axioms JsProof.Test262.DescriptorScripts.Controls1.hoisting_changed
#print axioms JsProof.Test262.DescriptorScripts.Controls1.before_writes_ok
#print axioms JsProof.Test262.DescriptorScripts.Controls1.before_writes_changed
#print axioms JsProof.Test262.DescriptorScripts.Controls1.prefix_writes_ok
#print axioms JsProof.Test262.DescriptorScripts.Controls1.prefix_writes_changed

end JsProof.Test262.DescriptorScripts.Controls1
