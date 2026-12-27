import Test262Descriptor
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DescriptorScripts.IntegrityProjectionControls

private def checked (m : Modes) (helper : Bool) (s : String) : Option Bool := do
  let .ok ts := SearchScripts.lexAll s | none
  let some p := DescriptorScripts.parse ts | none
  return DescriptorScripts.check m helper p

theorem sealed_arguments_good : checked .both false r#"var a=(function(){return arguments;})(4);Object.seal(a);assert.sameValue(Object.isSealed(a),true);"# = some true := by kernel_rfl

theorem sealed_arguments_bad : checked .both false r#"var a=(function(){return arguments;})(4);Object.seal(a);assert.sameValue(Object.isSealed(a),false);"# = some false := by kernel_rfl

theorem frozen_arguments_good : checked .both false r#"var a=(function(){return arguments;}(4));Object.freeze(a);assert.sameValue(Object.getOwnPropertyDescriptor(a,'0').writable,false);"# = some true := by kernel_rfl

theorem frozen_arguments_bad : checked .both false r#"var a=(function(){return arguments;}(4));Object.freeze(a);assert.sameValue(Object.getOwnPropertyDescriptor(a,'0').writable,true);"# = some false := by kernel_rfl

theorem freeze_then_seal_good : checked .both false r#"var x=function(){};Object.freeze(x);Object.seal(x);assert.sameValue(Object.isFrozen(x),true);"# = some true := by kernel_rfl

theorem freeze_then_seal_bad : checked .both false r#"var x=function(){};Object.freeze(x);Object.seal(x);assert.sameValue(Object.isFrozen(x),false);"# = some false := by kernel_rfl

theorem seal_then_freeze_good : checked .both false r#"var x=function(){};Object.seal(x);Object.freeze(x);assert.sameValue(Object.isFrozen(x),true);"# = some true := by kernel_rfl

theorem seal_then_freeze_bad : checked .both false r#"var x=function(){};Object.seal(x);Object.freeze(x);assert.sameValue(Object.isFrozen(x),false);"# = some false := by kernel_rfl

theorem frozen_body_good : checked .both false r#"var x=function(){return 2;};Object.freeze(x);assert.sameValue(x(),2);"# = some true := by kernel_rfl

theorem frozen_body_bad : checked .both false r#"var x=function(){return 2;};Object.freeze(x);assert.sameValue(x(),3);"# = some false := by kernel_rfl

theorem string_unit_good : checked .both false r#"var x=new String('ab');Object.freeze(x);assert.sameValue(x[1],'b');"# = some true := by kernel_rfl

theorem string_unit_bad : checked .both false r#"var x=new String('ab');Object.freeze(x);assert.sameValue(x[1],'a');"# = some false := by kernel_rfl

theorem boxed_closed_good : checked .both false r#"var x=new String('ab');Object.preventExtensions(x);assert.sameValue(Object.isFrozen(x),true);"# = some true := by kernel_rfl

theorem boxed_closed_bad : checked .both false r#"var x=new String('ab');Object.preventExtensions(x);assert.sameValue(Object.isFrozen(x),false);"# = some false := by kernel_rfl

theorem sealed_error_good : checked .both false r#"var x=new Error();Object.seal(x);assert.sameValue(Object.isSealed(x),true);"# = some true := by kernel_rfl

theorem sealed_error_bad : checked .both false r#"var x=new Error();Object.seal(x);assert.sameValue(Object.isSealed(x),false);"# = some false := by kernel_rfl

theorem sealed_date_good : checked .both false r#"var x=new Date(0);Object.seal(x);assert.sameValue(Object.isSealed(x),true);"# = some true := by kernel_rfl

theorem sealed_date_bad : checked .both false r#"var x=new Date(0);Object.seal(x);assert.sameValue(Object.isSealed(x),false);"# = some false := by kernel_rfl

theorem frozen_regexp_good : checked .both false r#"var x=new RegExp();Object.freeze(x);assert.sameValue(Object.isFrozen(x),true);"# = some true := by kernel_rfl

theorem frozen_regexp_bad : checked .both false r#"var x=new RegExp();Object.freeze(x);assert.sameValue(Object.isFrozen(x),false);"# = some false := by kernel_rfl

theorem null_identity_good : checked .both false r#"assert.sameValue(Object.freeze(null),null);"# = some true := by kernel_rfl

theorem null_identity_bad : checked .both false r#"assert.sameValue(Object.freeze(null),undefined);"# = some false := by kernel_rfl

theorem symbol_identity_good : checked .both false r#"var k=Symbol();assert.sameValue(Object.seal(k),k);"# = some true := by kernel_rfl

theorem symbol_identity_bad : checked .both false r#"var k=Symbol();assert.sameValue(Object.seal(k),undefined);"# = some false := by kernel_rfl

end JsProof.Test262.DescriptorScripts.IntegrityProjectionControls

#print axioms JsProof.Test262.DescriptorScripts.IntegrityProjectionControls.sealed_arguments_good
#print axioms JsProof.Test262.DescriptorScripts.IntegrityProjectionControls.sealed_arguments_bad
#print axioms JsProof.Test262.DescriptorScripts.IntegrityProjectionControls.frozen_arguments_good
#print axioms JsProof.Test262.DescriptorScripts.IntegrityProjectionControls.frozen_arguments_bad
#print axioms JsProof.Test262.DescriptorScripts.IntegrityProjectionControls.freeze_then_seal_good
#print axioms JsProof.Test262.DescriptorScripts.IntegrityProjectionControls.freeze_then_seal_bad
#print axioms JsProof.Test262.DescriptorScripts.IntegrityProjectionControls.seal_then_freeze_good
#print axioms JsProof.Test262.DescriptorScripts.IntegrityProjectionControls.seal_then_freeze_bad
#print axioms JsProof.Test262.DescriptorScripts.IntegrityProjectionControls.frozen_body_good
#print axioms JsProof.Test262.DescriptorScripts.IntegrityProjectionControls.frozen_body_bad
#print axioms JsProof.Test262.DescriptorScripts.IntegrityProjectionControls.string_unit_good
#print axioms JsProof.Test262.DescriptorScripts.IntegrityProjectionControls.string_unit_bad
#print axioms JsProof.Test262.DescriptorScripts.IntegrityProjectionControls.boxed_closed_good
#print axioms JsProof.Test262.DescriptorScripts.IntegrityProjectionControls.boxed_closed_bad
#print axioms JsProof.Test262.DescriptorScripts.IntegrityProjectionControls.sealed_error_good
#print axioms JsProof.Test262.DescriptorScripts.IntegrityProjectionControls.sealed_error_bad
#print axioms JsProof.Test262.DescriptorScripts.IntegrityProjectionControls.sealed_date_good
#print axioms JsProof.Test262.DescriptorScripts.IntegrityProjectionControls.sealed_date_bad
#print axioms JsProof.Test262.DescriptorScripts.IntegrityProjectionControls.frozen_regexp_good
#print axioms JsProof.Test262.DescriptorScripts.IntegrityProjectionControls.frozen_regexp_bad
#print axioms JsProof.Test262.DescriptorScripts.IntegrityProjectionControls.null_identity_good
#print axioms JsProof.Test262.DescriptorScripts.IntegrityProjectionControls.null_identity_bad
#print axioms JsProof.Test262.DescriptorScripts.IntegrityProjectionControls.symbol_identity_good
#print axioms JsProof.Test262.DescriptorScripts.IntegrityProjectionControls.symbol_identity_bad
