import Test262DescriptorSetter
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DescriptorSetter.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := DescriptorSetter.lexAll s | return false
  return (DescriptorSetter.parse ts).isSome

theorem excluded_ordinary_only : admitted r#"var visited=false;function mark(){}var room={};Object.defineProperty(room,"level",{set:mark,configurable:true});Object.freeze(room);room.level=0;assert.sameValue(visited,true);verifyProperty(room,"level",{configurable:false});"# = false := by kernel_rfl
theorem excluded_dynamic_key : admitted r#"var visited=false;function mark(){visited=true;}var room={};Object.defineProperty(room,"level",{set:mark,configurable:true});Object.freeze(room);room[visited]=0;assert.sameValue(visited,true);verifyProperty(room,"level",{configurable:false});"# = false := by kernel_rfl
theorem excluded_dynamic_value : admitted r#"var visited=false;function mark(){visited=true;}var room={};Object.defineProperty(room,"level",{set:mark,configurable:true});Object.freeze(room);room.level=visited();assert.sameValue(visited,true);verifyProperty(room,"level",{configurable:false});"# = false := by kernel_rfl
theorem excluded_reserved : admitted r#"var visited=false;function mark(arguments){visited=true;}var room={};Object.defineProperty(room,"level",{set:mark,configurable:true});Object.freeze(room);room.level=0;assert.sameValue(visited,true);verifyProperty(room,"level",{configurable:false});"# = false := by kernel_rfl
theorem excluded_bad_diagnostic : admitted r#"var receiver;function seen(input){receiver=this;}var unit={};function view(){return 9;}Object.defineProperty(unit,'top',{get:view,set:seen,enumerable:true});Object.freeze(unit);verifyEqualTo(unit,'top',9);unit.top=12;assert.sameValue(receiver,unit);var info=Object.getOwnPropertyDescriptor(unit,'top');if(info.writable){throw new Test262Error('flag '+JSON.parse(info));}"# = false := by kernel_rfl
theorem excluded_bad_throw : admitted r#"var receiver;function seen(input){receiver=this;}var unit={};function view(){return 9;}Object.defineProperty(unit,'top',{get:view,set:seen,enumerable:true});Object.freeze(unit);verifyEqualTo(unit,'top',9);unit.top=12;assert.sameValue(receiver,unit);var info=Object.getOwnPropertyDescriptor(unit,'top');if(info.writable){throw
new Test262Error('flag '+JSON.stringify(info));}"# = false := by kernel_rfl

#print axioms JsProof.Test262.DescriptorSetter.Boundary.excluded_ordinary_only
#print axioms JsProof.Test262.DescriptorSetter.Boundary.excluded_dynamic_key
#print axioms JsProof.Test262.DescriptorSetter.Boundary.excluded_dynamic_value
#print axioms JsProof.Test262.DescriptorSetter.Boundary.excluded_reserved
#print axioms JsProof.Test262.DescriptorSetter.Boundary.excluded_bad_diagnostic
#print axioms JsProof.Test262.DescriptorSetter.Boundary.excluded_bad_throw

end JsProof.Test262.DescriptorSetter.Boundary
