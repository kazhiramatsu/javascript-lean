import Test262TypedDefineResize
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.TypedDefineResize.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := TypedDefineResize.lexAll s | return false
  return (TypedDefineResize.parse ts).isSome

theorem excluded_new_line : admitted r#"for(let ctor of ctors){const rab=CreateResizableArrayBuffer(4*ctor.BYTES_PER_ELEMENT,8*ctor.BYTES_PER_ELEMENT);const lengthTrackingWithOffset=new ctor(rab,2*ctor.BYTES_PER_ELEMENT);rab.resize(1*ctor.BYTES_PER_ELEMENT);const evil={toString:()=>{rab.resize(5*ctor.BYTES_PER_ELEMENT);return
2;}};Object.defineProperty(lengthTrackingWithOffset,evil,{value:MayNeedBigInt(lengthTrackingWithOffset,17)});assert.compareArray(ToNumbers(lengthTrackingWithOffset),[0,0,17]);}"# = false := by kernel_rfl
theorem excluded_broadened : admitted r#"for(let ctor of ctors){const rab=CreateResizableArrayBuffer(4*ctor.BYTES_PER_ELEMENT,8*ctor.BYTES_PER_ELEMENT);const lengthTrackingWithOffset=new ctor(rab,2*ctor.BYTES_PER_ELEMENT);rab.resize(1*ctor.BYTES_PER_ELEMENT);const evil={toString:()/*
*/=>{rab.resize(5*ctor.BYTES_PER_ELEMENT);return 2;}};Object.defineProperty(lengthTrackingWithOffset,evil,{value:MayNeedBigInt(lengthTrackingWithOffset,17)});assert.compareArray(ToNumbers(lengthTrackingWithOffset),[0,0,17]);}"# = false := by kernel_rfl
theorem excluded_receiver : admitted r#"for(let ctor of ctors){const rab=CreateResizableArrayBuffer(4*ctor.BYTES_PER_ELEMENT,8*ctor.BYTES_PER_ELEMENT);const fixedLength=new ctor(rab,0,3);const evil={toString:()=>{rab.resize(1*ctor.BYTES_PER_ELEMENT);return 0;}};assert.throws(TypeError,()=>{Object.defineProperty(fixedLength,evil,{value:MayNeedBigInt(lengthTracking,19)});});}"# = false := by kernel_rfl
theorem excluded_bypass : admitted r#"for(let ctor of ctors){const rab=CreateResizableArrayBuffer(4*ctor.BYTES_PER_ELEMENT,8*ctor.BYTES_PER_ELEMENT);const fixedLength=new ctor(rab,0,3);const evil={toString:()=>{rab.resize(1*ctor.BYTES_PER_ELEMENT);return 0;}};assert.throws(TypeError,()=>{Object.defineProperty(fixedLength,0,{value:MayNeedBigInt(fixedLength,19)});});}"# = false := by kernel_rfl
theorem excluded_unknown : admitted r#"for(let ctor of ctors){const rab=CreateResizableArrayBuffer(4*ctor.BYTES_PER_ELEMENT,8*ctor.BYTES_PER_ELEMENT);const fixedLength=new ctor(rab,0,3);const evil={valueOf:()=>{rab.resize(1*ctor.BYTES_PER_ELEMENT);return 0;}};assert.throws(TypeError,()=>{Object.defineProperty(fixedLength,evil,{value:MayNeedBigInt(fixedLength,19)});});}"# = false := by kernel_rfl

#print axioms JsProof.Test262.TypedDefineResize.Boundary.excluded_new_line
#print axioms JsProof.Test262.TypedDefineResize.Boundary.excluded_broadened
#print axioms JsProof.Test262.TypedDefineResize.Boundary.excluded_receiver
#print axioms JsProof.Test262.TypedDefineResize.Boundary.excluded_bypass
#print axioms JsProof.Test262.TypedDefineResize.Boundary.excluded_unknown

end JsProof.Test262.TypedDefineResize.Boundary
