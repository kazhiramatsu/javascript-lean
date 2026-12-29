import Test262TypedDefineSeries
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.TypedDefineSeries.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := TypedDefineSeries.lexAll s | none
  let c ← TypedDefineSeries.parse ts
  return TypedDefineSeries.check c

theorem lost_truncation : checked r#"function DefinePropertiesMayNeedBigInt(ta,index,value){const values={};values[index]={value:MayNeedBigInt(ta,value)};Object.defineProperties(ta,values);}
for(let ctor of ctors){const rab=CreateResizableArrayBuffer(4*ctor.BYTES_PER_ELEMENT,8*ctor.BYTES_PER_ELEMENT);
const lengthTrackingWithOffset=new ctor(rab,1*ctor.BYTES_PER_ELEMENT);
const taFull=new ctor(rab,0);
DefinePropertiesMayNeedBigInt(lengthTrackingWithOffset,1,16);
assert.compareArray(ToNumbers(taFull),[0,0,16,0]);
rab.resize(1*ctor.BYTES_PER_ELEMENT);
assert.throws(TypeError,()=>{DefinePropertiesMayNeedBigInt(lengthTrackingWithOffset,1,16);});
rab.resize(3*ctor.BYTES_PER_ELEMENT);
assert.compareArray(ToNumbers(taFull),[0,0,16]);
}"# = some false := by kernel_rfl
theorem relative_index : checked r#"function DefinePropertyMayNeedBigInt(ta,index,value){Object.defineProperty(ta,index,{value:MayNeedBigInt(ta,value)});}
for(let ctor of ctors){const rab=CreateResizableArrayBuffer(4*ctor.BYTES_PER_ELEMENT,8*ctor.BYTES_PER_ELEMENT);
const lengthTrackingWithOffset=new ctor(rab,1*ctor.BYTES_PER_ELEMENT);
const taFull=new ctor(rab,0);
rab.resize(0*ctor.BYTES_PER_ELEMENT);
rab.resize(4*ctor.BYTES_PER_ELEMENT);
DefinePropertyMayNeedBigInt(lengthTrackingWithOffset,1,16);
assert.compareArray(ToNumbers(taFull),[0,16,0,0]);
}"# = some false := by kernel_rfl

#print axioms JsProof.Test262.TypedDefineSeries.Wrong.lost_truncation
#print axioms JsProof.Test262.TypedDefineSeries.Wrong.relative_index

end JsProof.Test262.TypedDefineSeries.Wrong
