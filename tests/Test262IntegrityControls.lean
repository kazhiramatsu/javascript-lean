import Test262Descriptor
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DescriptorScripts.IntegrityControls

private def checked (m : Modes) (helper : Bool) (s : String) : Option Bool := do
  let .ok ts := SearchScripts.lexAll s | none
  let some p := DescriptorScripts.parse ts | none
  return DescriptorScripts.check m helper p

theorem freeze_identity_good : checked .both false r#"var x={a:7};var y=Object.freeze(x);assert.sameValue(y,x);"# = some true := by kernel_rfl

theorem freeze_identity_bad : checked .both false r#"var x={a:7};var y=Object.freeze(x);assert.sameValue(y,{});"# = some false := by kernel_rfl

theorem seal_keeps_write_good : checked .both false r#"var x={a:1};Object.seal(x);x.a=2;assert.sameValue(x.a,2);"# = some true := by kernel_rfl

theorem seal_keeps_write_bad : checked .both false r#"var x={a:1};Object.seal(x);x.a=2;assert.sameValue(x.a,1);"# = some false := by kernel_rfl

theorem frozen_implies_sealed_good : checked .both false r#"var x={a:1};Object.freeze(x);assert.sameValue(Object.isSealed(x),true);"# = some true := by kernel_rfl

theorem frozen_implies_sealed_bad : checked .both false r#"var x={a:1};Object.freeze(x);assert.sameValue(Object.isSealed(x),false);"# = some false := by kernel_rfl

theorem seal_not_freeze_good : checked .both false r#"var x={a:1};Object.seal(x);assert.sameValue(Object.isFrozen(x),false);"# = some true := by kernel_rfl

theorem seal_not_freeze_bad : checked .both false r#"var x={a:1};Object.seal(x);assert.sameValue(Object.isFrozen(x),true);"# = some false := by kernel_rfl

theorem empty_closed_good : checked .both false r#"var x={};Object.preventExtensions(x);assert.sameValue(Object.isFrozen(x),true);"# = some true := by kernel_rfl

theorem empty_closed_bad : checked .both false r#"var x={};Object.preventExtensions(x);assert.sameValue(Object.isFrozen(x),false);"# = some false := by kernel_rfl

theorem length_lock_good : checked .both false r#"var x=[1,2];Object.freeze(x);assert.sameValue(Object.getOwnPropertyDescriptor(x,"length").writable,false);"# = some true := by kernel_rfl

theorem length_lock_bad : checked .both false r#"var x=[1,2];Object.freeze(x);assert.sameValue(Object.getOwnPropertyDescriptor(x,"length").writable,true);"# = some false := by kernel_rfl

theorem sealed_length_good : checked .both false r#"var x=[1,2];Object.seal(x);assert.sameValue(Object.getOwnPropertyDescriptor(x,"length").writable,true);"# = some true := by kernel_rfl

theorem sealed_length_bad : checked .both false r#"var x=[1,2];Object.seal(x);assert.sameValue(Object.getOwnPropertyDescriptor(x,"length").writable,false);"# = some false := by kernel_rfl

theorem symbol_lock_good : checked .both false r#"var k=Symbol();var x={};x[k]=1;Object.freeze(x);assert.sameValue(Reflect.defineProperty(x,k,{value:2}),false);"# = some true := by kernel_rfl

theorem symbol_lock_bad : checked .both false r#"var k=Symbol();var x={};x[k]=1;Object.freeze(x);assert.sameValue(Reflect.defineProperty(x,k,{value:2}),true);"# = some false := by kernel_rfl

theorem inherited_good : checked .both false r#"var p={x:1};var x=Object.create(p);Object.freeze(x);assert.sameValue(Object.isExtensible(p),true);"# = some true := by kernel_rfl

theorem inherited_bad : checked .both false r#"var p={x:1};var x=Object.create(p);Object.freeze(x);assert.sameValue(Object.isExtensible(p),false);"# = some false := by kernel_rfl

theorem no_get_good : checked .both false r#"var absent=null;var x={};Object.defineProperty(x,'a',{get:function(){return absent.x;},configurable:true});Object.freeze(x);assert.sameValue(Object.isFrozen(x),true);"# = some true := by kernel_rfl

theorem no_get_bad : checked .both false r#"var absent=null;var x={};Object.defineProperty(x,'a',{get:function(){return absent.x;},configurable:true});Object.freeze(x);assert.sameValue(Object.isFrozen(x),false);"# = some false := by kernel_rfl

theorem accessor_identity_good : checked .both false r#"var f=function(){return 1;};var x={};Object.defineProperty(x,'a',{get:f,configurable:true});Object.freeze(x);assert.sameValue(Object.getOwnPropertyDescriptor(x,'a').get,f);"# = some true := by kernel_rfl

theorem accessor_identity_bad : checked .both false r#"var f=function(){return 1;};var x={};Object.defineProperty(x,'a',{get:f,configurable:true});Object.freeze(x);assert.sameValue(Object.getOwnPropertyDescriptor(x,'a').get,undefined);"# = some false := by kernel_rfl

theorem nested_mutable_good : checked .both false r#"var y={a:3};var x={v:y};Object.freeze(x);y.a=4;assert.sameValue(x.v.a,4);"# = some true := by kernel_rfl

theorem nested_mutable_bad : checked .both false r#"var y={a:3};var x={v:y};Object.freeze(x);y.a=4;assert.sameValue(x.v.a,3);"# = some false := by kernel_rfl

end JsProof.Test262.DescriptorScripts.IntegrityControls

#print axioms JsProof.Test262.DescriptorScripts.IntegrityControls.freeze_identity_good
#print axioms JsProof.Test262.DescriptorScripts.IntegrityControls.freeze_identity_bad
#print axioms JsProof.Test262.DescriptorScripts.IntegrityControls.seal_keeps_write_good
#print axioms JsProof.Test262.DescriptorScripts.IntegrityControls.seal_keeps_write_bad
#print axioms JsProof.Test262.DescriptorScripts.IntegrityControls.frozen_implies_sealed_good
#print axioms JsProof.Test262.DescriptorScripts.IntegrityControls.frozen_implies_sealed_bad
#print axioms JsProof.Test262.DescriptorScripts.IntegrityControls.seal_not_freeze_good
#print axioms JsProof.Test262.DescriptorScripts.IntegrityControls.seal_not_freeze_bad
#print axioms JsProof.Test262.DescriptorScripts.IntegrityControls.empty_closed_good
#print axioms JsProof.Test262.DescriptorScripts.IntegrityControls.empty_closed_bad
#print axioms JsProof.Test262.DescriptorScripts.IntegrityControls.length_lock_good
#print axioms JsProof.Test262.DescriptorScripts.IntegrityControls.length_lock_bad
#print axioms JsProof.Test262.DescriptorScripts.IntegrityControls.sealed_length_good
#print axioms JsProof.Test262.DescriptorScripts.IntegrityControls.sealed_length_bad
#print axioms JsProof.Test262.DescriptorScripts.IntegrityControls.symbol_lock_good
#print axioms JsProof.Test262.DescriptorScripts.IntegrityControls.symbol_lock_bad
#print axioms JsProof.Test262.DescriptorScripts.IntegrityControls.inherited_good
#print axioms JsProof.Test262.DescriptorScripts.IntegrityControls.inherited_bad
#print axioms JsProof.Test262.DescriptorScripts.IntegrityControls.no_get_good
#print axioms JsProof.Test262.DescriptorScripts.IntegrityControls.no_get_bad
#print axioms JsProof.Test262.DescriptorScripts.IntegrityControls.accessor_identity_good
#print axioms JsProof.Test262.DescriptorScripts.IntegrityControls.accessor_identity_bad
#print axioms JsProof.Test262.DescriptorScripts.IntegrityControls.nested_mutable_good
#print axioms JsProof.Test262.DescriptorScripts.IntegrityControls.nested_mutable_bad
