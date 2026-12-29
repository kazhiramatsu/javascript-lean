import Test262TypedDefineSeries
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.TypedDefineSeries.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := TypedDefineSeries.lexAll s | return false
  return (TypedDefineSeries.parse ts).isSome

theorem excluded_wrong_callee : admitted r#"function DefinePropertyMayNeedBigInt(ta,index,value){Object.defineProperty(ta,index,{value:MayNeedBigInt(ta,value)});}
for(let ctor of ctors){const rab=CreateResizableArrayBuffer(4*ctor.BYTES_PER_ELEMENT,8*ctor.BYTES_PER_ELEMENT);
const lengthTrackingWithOffset=new ctor(rab,1*ctor.BYTES_PER_ELEMENT);
const taFull=new ctor(rab,0);
rab.resize(0*ctor.BYTES_PER_ELEMENT);
rab.resize(4*ctor.BYTES_PER_ELEMENT);
DefinePropertiesMayNeedBigInt(lengthTrackingWithOffset,1,16);
assert.compareArray(ToNumbers(taFull),[0,0,16,0]);
}"# = false := by kernel_rfl
theorem excluded_different_slot : admitted r#"function DefinePropertyMayNeedBigInt(ta,index,value){Object.defineProperty(ta,index,{value:MayNeedBigInt(ta,value)});}
for(let ctor of ctors){const rab=CreateResizableArrayBuffer(4*ctor.BYTES_PER_ELEMENT,8*ctor.BYTES_PER_ELEMENT);
const lengthTrackingWithOffset=new ctor(rab,1*ctor.BYTES_PER_ELEMENT);
const taFull=new ctor(rab,0);
rab.resize(0*ctor.BYTES_PER_ELEMENT);
rab.resize(4*ctor.BYTES_PER_ELEMENT);
DefinePropertyMayNeedBigInt(fixedLength,1,16);
assert.compareArray(ToNumbers(taFull),[0,0,16,0]);
}"# = false := by kernel_rfl
theorem excluded_other_value : admitted r#"function DefinePropertiesMayNeedBigInt(ta,index,value){const values={};values[index]={value:MayNeedBigInt(ta,index)};Object.defineProperties(ta,values);}
for(let ctor of ctors){const rab=CreateResizableArrayBuffer(4*ctor.BYTES_PER_ELEMENT,8*ctor.BYTES_PER_ELEMENT);
const lengthTrackingWithOffset=new ctor(rab,1*ctor.BYTES_PER_ELEMENT);
const taFull=new ctor(rab,0);
DefinePropertiesMayNeedBigInt(lengthTrackingWithOffset,1,16);
assert.compareArray(ToNumbers(taFull),[0,0,16,0]);
rab.resize(1*ctor.BYTES_PER_ELEMENT);
assert.throws(TypeError,()=>{DefinePropertiesMayNeedBigInt(lengthTrackingWithOffset,1,16);});
rab.resize(3*ctor.BYTES_PER_ELEMENT);
assert.compareArray(ToNumbers(taFull),[0,0,0]);
}"# = false := by kernel_rfl
theorem excluded_arrow_break : admitted r#"function DefinePropertiesMayNeedBigInt(ta,index,value){const values={};values[index]={value:MayNeedBigInt(ta,value)};Object.defineProperties(ta,values);}
for(let ctor of ctors){const rab=CreateResizableArrayBuffer(4*ctor.BYTES_PER_ELEMENT,8*ctor.BYTES_PER_ELEMENT);
const lengthTrackingWithOffset=new ctor(rab,1*ctor.BYTES_PER_ELEMENT);
const taFull=new ctor(rab,0);
DefinePropertiesMayNeedBigInt(lengthTrackingWithOffset,1,16);
assert.compareArray(ToNumbers(taFull),[0,0,16,0]);
rab.resize(1*ctor.BYTES_PER_ELEMENT);
assert.throws(TypeError,()
=>{DefinePropertiesMayNeedBigInt(lengthTrackingWithOffset,1,16);});
rab.resize(3*ctor.BYTES_PER_ELEMENT);
assert.compareArray(ToNumbers(taFull),[0,0,0]);
}"# = false := by kernel_rfl
theorem excluded_observer : admitted r#"function DefinePropertiesMayNeedBigInt(ta,index,value){const values={};values[index]={value:MayNeedBigInt(ta,value)};Object.defineProperties(ta,values);}
for(let ctor of ctors){const rab=CreateResizableArrayBuffer(4*ctor.BYTES_PER_ELEMENT,8*ctor.BYTES_PER_ELEMENT);
const lengthTrackingWithOffset=new ctor(rab,1*ctor.BYTES_PER_ELEMENT);
const taFull=new ctor(rab,0);
DefinePropertiesMayNeedBigInt(lengthTrackingWithOffset,1,16);
assert.compareArray(ToNumbers(lengthTrackingWithOffset),[0,0,16,0]);
rab.resize(1*ctor.BYTES_PER_ELEMENT);
assert.throws(TypeError,()=>{DefinePropertiesMayNeedBigInt(lengthTrackingWithOffset,1,16);});
rab.resize(3*ctor.BYTES_PER_ELEMENT);
assert.compareArray(ToNumbers(taFull),[0,0,0]);
}"# = false := by kernel_rfl

#print axioms JsProof.Test262.TypedDefineSeries.Boundary.excluded_wrong_callee
#print axioms JsProof.Test262.TypedDefineSeries.Boundary.excluded_different_slot
#print axioms JsProof.Test262.TypedDefineSeries.Boundary.excluded_other_value
#print axioms JsProof.Test262.TypedDefineSeries.Boundary.excluded_arrow_break
#print axioms JsProof.Test262.TypedDefineSeries.Boundary.excluded_observer

end JsProof.Test262.TypedDefineSeries.Boundary
