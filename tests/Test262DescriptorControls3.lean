import Test262Descriptor
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DescriptorScripts.Controls3

private def checked (m : Modes) (helper : Bool) (s : String) : Option Bool := do
  let .ok ts := SearchScripts.lexAll s | none
  let some p := DescriptorScripts.parse ts | none
  return DescriptorScripts.check m helper p

theorem array_extend_ok : checked .both false r#"var a=[]; Object.defineProperty(a,2,{value:3});
assert.sameValue(a.length, 3);"# = some true := by kernel_rfl

theorem array_extend_changed : checked .both false r#"var a=[]; Object.defineProperty(a,2,{value:3});
assert.sameValue(a.length, 2);"# = some false := by kernel_rfl

theorem array_limit_ok : checked .both false r#"var a=[]; Object.defineProperty(a,4294967295,{value:2});
assert.sameValue(a.length, 0);"# = some true := by kernel_rfl

theorem array_limit_changed : checked .both false r#"var a=[]; Object.defineProperty(a,4294967295,{value:2});
assert.sameValue(a.length, 4294967295);"# = some false := by kernel_rfl

theorem array_shrink_ok : checked .both false r#"var a=[1,2,3,4]; Object.defineProperty(a,1,{configurable:false}); assert.throws(TypeError,function(){Object.defineProperty(a,"length",{value:0,writable:false});});
assert.sameValue(a.length, 2);"# = some true := by kernel_rfl

theorem array_shrink_changed : checked .both false r#"var a=[1,2,3,4]; Object.defineProperty(a,1,{configurable:false}); assert.throws(TypeError,function(){Object.defineProperty(a,"length",{value:0,writable:false});});
assert.sameValue(a.length, 4);"# = some false := by kernel_rfl

theorem array_lock_ok : checked .both false r#"var a=[1,2,3]; Object.defineProperty(a,1,{configurable:false}); assert.sameValue(Reflect.defineProperty(a,"length",{value:0,writable:false}),false);
assert.sameValue(Object.getOwnPropertyDescriptor(a,"length").writable, false);"# = some true := by kernel_rfl

theorem array_lock_changed : checked .both false r#"var a=[1,2,3]; Object.defineProperty(a,1,{configurable:false}); assert.sameValue(Reflect.defineProperty(a,"length",{value:0,writable:false}),false);
assert.sameValue(Object.getOwnPropertyDescriptor(a,"length").writable, true);"# = some false := by kernel_rfl

theorem array_readback_ok : checked .both true r#"var a=[1,2,3]; verifyProperty(a,"length",{writable:true});
assert.sameValue(a[2], 3);"# = some true := by kernel_rfl

theorem array_readback_changed : checked .both true r#"var a=[1,2,3]; verifyProperty(a,"length",{writable:true});
assert.sameValue(a[2], undefined);"# = some false := by kernel_rfl

theorem array_range_ok : checked .both false r#"var a=[1,2]; assert.throws(RangeError,function(){ Object.defineProperties(a,{length:{value:-1}}); });
assert.sameValue(a.length, 2);"# = some true := by kernel_rfl

theorem array_range_changed : checked .both false r#"var a=[1,2]; assert.throws(RangeError,function(){ Object.defineProperties(a,{length:{value:-1}}); });
assert.sameValue(a.length, 0);"# = some false := by kernel_rfl

theorem array_hole_ok : checked .both false r#"var a=[1,,3]; Object.defineProperty(a,"length",{value:2});
assert.sameValue(a.hasOwnProperty(1), false);"# = some true := by kernel_rfl

theorem array_hole_changed : checked .both false r#"var a=[1,,3]; Object.defineProperty(a,"length",{value:2});
assert.sameValue(a.hasOwnProperty(1), true);"# = some false := by kernel_rfl

theorem only_strict_ok : checked .strict false r#"var o={}; Object.defineProperty(o,"x",{}); assert.throws(TypeError,function(){o.x=1;});
assert.sameValue(o.x, undefined);"# = some true := by kernel_rfl

theorem only_strict_changed : checked .strict false r#"var o={}; Object.defineProperty(o,"x",{}); assert.throws(TypeError,function(){o.x=1;});
assert.sameValue(o.x, 1);"# = some false := by kernel_rfl

theorem only_sloppy_ok : checked .sloppy false r#"var o={}; Object.defineProperty(o,"x",{}); o.x=1; delete o.x;
assert.sameValue(o.hasOwnProperty("x"), true);"# = some true := by kernel_rfl

theorem only_sloppy_changed : checked .sloppy false r#"var o={}; Object.defineProperty(o,"x",{}); o.x=1; delete o.x;
assert.sameValue(o.hasOwnProperty("x"), false);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.DescriptorScripts.Controls3.array_extend_ok
#print axioms JsProof.Test262.DescriptorScripts.Controls3.array_extend_changed
#print axioms JsProof.Test262.DescriptorScripts.Controls3.array_limit_ok
#print axioms JsProof.Test262.DescriptorScripts.Controls3.array_limit_changed
#print axioms JsProof.Test262.DescriptorScripts.Controls3.array_shrink_ok
#print axioms JsProof.Test262.DescriptorScripts.Controls3.array_shrink_changed
#print axioms JsProof.Test262.DescriptorScripts.Controls3.array_lock_ok
#print axioms JsProof.Test262.DescriptorScripts.Controls3.array_lock_changed
#print axioms JsProof.Test262.DescriptorScripts.Controls3.array_readback_ok
#print axioms JsProof.Test262.DescriptorScripts.Controls3.array_readback_changed
#print axioms JsProof.Test262.DescriptorScripts.Controls3.array_range_ok
#print axioms JsProof.Test262.DescriptorScripts.Controls3.array_range_changed
#print axioms JsProof.Test262.DescriptorScripts.Controls3.array_hole_ok
#print axioms JsProof.Test262.DescriptorScripts.Controls3.array_hole_changed
#print axioms JsProof.Test262.DescriptorScripts.Controls3.only_strict_ok
#print axioms JsProof.Test262.DescriptorScripts.Controls3.only_strict_changed
#print axioms JsProof.Test262.DescriptorScripts.Controls3.only_sloppy_ok
#print axioms JsProof.Test262.DescriptorScripts.Controls3.only_sloppy_changed

end JsProof.Test262.DescriptorScripts.Controls3
