import Test262DescriptorSetter
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DescriptorSetter.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := DescriptorSetter.lexAll s | none
  let c ← DescriptorSetter.parse ts
  return DescriptorSetter.check c

theorem stayed_false : checked r#"var visited=false;function mark(){visited=true;}var room={};Object.defineProperty(room,"level",{set:mark,configurable:true});Object.freeze(room);room.level=0;assert.sameValue(visited,false);verifyProperty(room,"level",{configurable:false});"# = some false := by kernel_rfl
theorem wrong_receiver : checked r#"var receiver;function seen(input){receiver=this;}var unit={};function view(){return 9;}Object.defineProperty(unit,'top',{get:view,set:seen,enumerable:true});Object.freeze(unit);verifyEqualTo(unit,'top',9);unit.top=12;assert.sameValue(receiver,12);var info=Object.getOwnPropertyDescriptor(unit,'top');if(info.writable){throw new Test262Error('flag '+JSON.stringify(info));}"# = some false := by kernel_rfl

#print axioms JsProof.Test262.DescriptorSetter.Wrong.stayed_false
#print axioms JsProof.Test262.DescriptorSetter.Wrong.wrong_receiver

end JsProof.Test262.DescriptorSetter.Wrong
