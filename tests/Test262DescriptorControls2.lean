import Test262Descriptor
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DescriptorScripts.Controls2

private def checked (m : Modes) (helper : Bool) (s : String) : Option Bool := do
  let .ok ts := SearchScripts.lexAll s | none
  let some p := DescriptorScripts.parse ts | none
  return DescriptorScripts.check m helper p

theorem index_order_ok : checked .both false r#"var obj={}; Object.defineProperty(obj,1,{value:1}); assert.throws(TypeError, function(){ Object.defineProperties(obj, {p:{value:7}, 1:{value:4}, 0:{value:5}}); });
assert.sameValue(obj[0], 5);"# = some true := by kernel_rfl

theorem index_order_changed : checked .both false r#"var obj={}; Object.defineProperty(obj,1,{value:1}); assert.throws(TypeError, function(){ Object.defineProperties(obj, {p:{value:7}, 1:{value:4}, 0:{value:5}}); });
assert.sameValue(obj[0], undefined);"# = some false := by kernel_rfl

theorem shadow_ok : checked .both false r#"var p={x:2}; var o=Object.create(p,{x:{value:7}}); var found=false; for (var k in o) { if (k === "x") { found=true; } }
assert.sameValue(found, false);"# = some true := by kernel_rfl

theorem shadow_changed : checked .both false r#"var p={x:2}; var o=Object.create(p,{x:{value:7}}); var found=false; for (var k in o) { if (k === "x") { found=true; } }
assert.sameValue(found, true);"# = some false := by kernel_rfl

theorem inherited_fields_ok : checked .both false r#"var options=Object.create({enumerable:1,writable:true}); var o={}; Object.defineProperty(o,"x",options); o.x=5;
assert.sameValue(o.x, 5);"# = some true := by kernel_rfl

theorem inherited_fields_changed : checked .both false r#"var options=Object.create({enumerable:1,writable:true}); var o={}; Object.defineProperty(o,"x",options); o.x=5;
assert.sameValue(o.x, undefined);"# = some false := by kernel_rfl

theorem no_extensions_ok : checked .both false r#"var o={}; Object.preventExtensions(o);
assert.sameValue(Reflect.defineProperty(o,"x",{value:1}), false);"# = some true := by kernel_rfl

theorem no_extensions_changed : checked .both false r#"var o={}; Object.preventExtensions(o);
assert.sameValue(Reflect.defineProperty(o,"x",{value:1}), true);"# = some false := by kernel_rfl

theorem snapshot_ok : checked .both false r#"var o={x:1}; var d=Object.getOwnPropertyDescriptor(o,"x"); o.x=2;
assert.sameValue(d.value, 1);"# = some true := by kernel_rfl

theorem snapshot_changed : checked .both false r#"var o={x:1}; var d=Object.getOwnPropertyDescriptor(o,"x"); o.x=2;
assert.sameValue(d.value, 2);"# = some false := by kernel_rfl

theorem probe_write_ok : checked .both true r#"var o={a:1}; verifyProperty(o,"a",{writable:true});
assert.sameValue(o.a, 1);"# = some true := by kernel_rfl

theorem probe_write_changed : checked .both true r#"var o={a:1}; verifyProperty(o,"a",{writable:true});
assert.sameValue(o.a, 0);"# = some false := by kernel_rfl

theorem probe_remove_ok : checked .both true r#"var o={a:1}; verifyProperty(o,"a",{configurable:true});
assert.sameValue(o.hasOwnProperty("a"), false);"# = some true := by kernel_rfl

theorem probe_remove_changed : checked .both true r#"var o={a:1}; verifyProperty(o,"a",{configurable:true});
assert.sameValue(o.hasOwnProperty("a"), true);"# = some false := by kernel_rfl

theorem probe_restore_ok : checked .both true r#"var o={a:1}; verifyProperty(o,"a",{configurable:true},{restore:true});
assert.sameValue(o.a, 1);"# = some true := by kernel_rfl

theorem probe_restore_changed : checked .both true r#"var o={a:1}; verifyProperty(o,"a",{configurable:true},{restore:true});
assert.sameValue(o.a, undefined);"# = some false := by kernel_rfl

theorem probe_alternate_ok : checked .both true r#"var o={a:"unlikelyValue"}; verifyProperty(o,"a",{writable:true});
assert.sameValue(o.a, "unlikelyValue");"# = some true := by kernel_rfl

theorem probe_alternate_changed : checked .both true r#"var o={a:"unlikelyValue"}; verifyProperty(o,"a",{writable:true});
assert.sameValue(o.a, "unlikelyValue2");"# = some false := by kernel_rfl

theorem probe_symbol_ok : checked .both true r#"var o={}; var s=Symbol(); Object.defineProperty(o,s,{value:1,enumerable:true}); verifyProperty(o,s,{enumerable:true,value:1});
assert.sameValue(o[s], 1);"# = some true := by kernel_rfl

theorem probe_symbol_changed : checked .both true r#"var o={}; var s=Symbol(); Object.defineProperty(o,s,{value:1,enumerable:true}); verifyProperty(o,s,{enumerable:true,value:1});
assert.sameValue(o[s], undefined);"# = some false := by kernel_rfl

theorem box_truth_ok : checked .both false r#"var o={}; Object.defineProperty(o,"x",{enumerable:new Boolean(false)});
assert.sameValue(o.propertyIsEnumerable("x"), true);"# = some true := by kernel_rfl

theorem box_truth_changed : checked .both false r#"var o={}; Object.defineProperty(o,"x",{enumerable:new Boolean(false)});
assert.sameValue(o.propertyIsEnumerable("x"), false);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.DescriptorScripts.Controls2.index_order_ok
#print axioms JsProof.Test262.DescriptorScripts.Controls2.index_order_changed
#print axioms JsProof.Test262.DescriptorScripts.Controls2.shadow_ok
#print axioms JsProof.Test262.DescriptorScripts.Controls2.shadow_changed
#print axioms JsProof.Test262.DescriptorScripts.Controls2.inherited_fields_ok
#print axioms JsProof.Test262.DescriptorScripts.Controls2.inherited_fields_changed
#print axioms JsProof.Test262.DescriptorScripts.Controls2.no_extensions_ok
#print axioms JsProof.Test262.DescriptorScripts.Controls2.no_extensions_changed
#print axioms JsProof.Test262.DescriptorScripts.Controls2.snapshot_ok
#print axioms JsProof.Test262.DescriptorScripts.Controls2.snapshot_changed
#print axioms JsProof.Test262.DescriptorScripts.Controls2.probe_write_ok
#print axioms JsProof.Test262.DescriptorScripts.Controls2.probe_write_changed
#print axioms JsProof.Test262.DescriptorScripts.Controls2.probe_remove_ok
#print axioms JsProof.Test262.DescriptorScripts.Controls2.probe_remove_changed
#print axioms JsProof.Test262.DescriptorScripts.Controls2.probe_restore_ok
#print axioms JsProof.Test262.DescriptorScripts.Controls2.probe_restore_changed
#print axioms JsProof.Test262.DescriptorScripts.Controls2.probe_alternate_ok
#print axioms JsProof.Test262.DescriptorScripts.Controls2.probe_alternate_changed
#print axioms JsProof.Test262.DescriptorScripts.Controls2.probe_symbol_ok
#print axioms JsProof.Test262.DescriptorScripts.Controls2.probe_symbol_changed
#print axioms JsProof.Test262.DescriptorScripts.Controls2.box_truth_ok
#print axioms JsProof.Test262.DescriptorScripts.Controls2.box_truth_changed

end JsProof.Test262.DescriptorScripts.Controls2
