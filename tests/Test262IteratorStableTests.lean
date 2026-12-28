import Test262IteratorStableStage
import Test262Reflexivity

/-!
Synthetic controls independent of upstream files. Changed calls,
incorrect value kinds and stale state must not pass.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorStable
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 4300000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.IteratorStable.verify
#print axioms JsProof.Test262.IteratorStable.lexAll
#print axioms JsProof.Test262.IteratorStable.parse
#print axioms JsProof.Test262.IteratorStable.Setup.ready
#print axioms JsProof.Test262.IteratorStable.empty_image
#print axioms JsProof.Test262.IteratorStable.writeCell
#print axioms JsProof.Test262.IteratorStable.rewrite_cells
#print axioms JsProof.Test262.IteratorStable.change
#print axioms JsProof.Test262.IteratorStable.steps
#print axioms JsProof.Test262.IteratorStable.executes
#print axioms JsProof.Test262.IteratorStable.bound_iff
#print axioms JsProof.Test262.IteratorStable.distinct_nodup
#print axioms JsProof.Test262.IteratorStable.pair_two
#print axioms JsProof.Test262.IteratorStable.pair_four
#print axioms JsProof.Test262.IteratorStable.no_coercion
#print axioms JsProof.Test262.IteratorStable.invoked
#print axioms JsProof.Test262.IteratorStable.mapped
#print axioms JsProof.Test262.IteratorStable.compared
#print axioms JsProof.Test262.IteratorStable.mapped_all
#print axioms JsProof.Test262.IteratorStable.Expected.verified
#print axioms JsProof.Test262.IteratorStable.Query.bound
#print axioms JsProof.Test262.IteratorStable.prepared
#print axioms JsProof.Test262.IteratorStable.traverses
#print axioms JsProof.Test262.IteratorStable.preserved
#print axioms JsProof.Test262.IteratorStable.captured
#print axioms JsProof.Test262.IteratorStable.seen
#print axioms JsProof.Test262.IteratorStable.called
#print axioms JsProof.Test262.IteratorStable.running
#print axioms JsProof.Test262.IteratorStable.Ran.unique
#print axioms JsProof.Test262.IteratorStable.inspected
#print axioms JsProof.Test262.IteratorStable.sound
#print axioms JsProof.Test262.IteratorStable.passBoth
#print axioms JsProof.Test262.IteratorStable.Staged.observe
#print axioms JsProof.Test262.IteratorStable.Staged.stop
#print axioms JsProof.Test262.IteratorStable.Staged.more
#print axioms JsProof.Test262.IteratorStable.Staged.checked
#print axioms JsProof.Test262.IteratorStable.Staged.passBoth

def accepted (mode : Bool) (s : String) : Bool :=
  match lexAll s with
  | .ok ts => (parse ts).any (verify mode)
  | _ => false

theorem readThrough : accepted false "for(let ctor of ctors){const rab=CreateResizableArrayBuffer(3*ctor.BYTES_PER_ELEMENT,8*ctor.BYTES_PER_ELEMENT);const fixedLength=new ctor(rab,0,3);const fixedLengthWithOffset=new ctor(rab,1*ctor.BYTES_PER_ELEMENT,1);const lengthTracking=new ctor(rab,0);const lengthTrackingWithOffset=new ctor(rab,1*ctor.BYTES_PER_ELEMENT);const taWrite=new ctor(rab);\nfor(let i=0;i<3;++i){taWrite[i]=MayNeedBigInt(taWrite,2*i);}\nfunction isTwoOrFour(n){return n==2||n==4;}\nassert.sameValue(Number(Array.prototype.find.call(fixedLength,isTwoOrFour)),2);\nrab.resize(1*ctor.BYTES_PER_ELEMENT);\nassert.sameValue(Array.prototype.findIndex.call(fixedLength,isTwoOrFour),-1);\nrab.resize(3*ctor.BYTES_PER_ELEMENT);\ntaWrite[1]=MayNeedBigInt(taWrite,2);\nassert.sameValue(Array.prototype.findLastIndex.call(lengthTracking,isTwoOrFour),1);\n}\n" = true :=
  by kernel_rfl

theorem scalars : accepted false "for(let ctor of ctors){const rab=CreateResizableArrayBuffer(3*ctor.BYTES_PER_ELEMENT,8*ctor.BYTES_PER_ELEMENT);const fixedLength=new ctor(rab,0,3);const fixedLengthWithOffset=new ctor(rab,1*ctor.BYTES_PER_ELEMENT,1);const lengthTracking=new ctor(rab,0);const lengthTrackingWithOffset=new ctor(rab,1*ctor.BYTES_PER_ELEMENT);const taWrite=new ctor(rab);\nfor(let i=0;i<3;++i){taWrite[i]=MayNeedBigInt(taWrite,2*i);}\nfunction even(n){return Number(n)%2==0;}\nfunction div3(n){return Number(n)%3==0;}\nfunction over10(n){return Number(n)>10;}\nassert(Array.prototype.every.call(fixedLength,even));\nassert(!Array.prototype.every.call(lengthTracking,div3));\nassert(!Array.prototype.some.call(lengthTrackingWithOffset,over10));\n}\n" = true :=
  by kernel_rfl

theorem filtering : accepted true "for(let ctor of ctors){const rab=CreateResizableArrayBuffer(3*ctor.BYTES_PER_ELEMENT,8*ctor.BYTES_PER_ELEMENT);const fixedLength=new ctor(rab,0,3);const fixedLengthWithOffset=new ctor(rab,1*ctor.BYTES_PER_ELEMENT,1);const lengthTracking=new ctor(rab,0);const lengthTrackingWithOffset=new ctor(rab,1*ctor.BYTES_PER_ELEMENT);const taWrite=new ctor(rab);\nfor(let i=0;i<3;++i){taWrite[i]=MayNeedBigInt(taWrite,2*i);}\nfunction isEven(n){return n!=undefined&&Number(n)%2==0;}\nassert.compareArray(ToNumbers(Array.prototype.filter.call(fixedLength,isEven)),[0,2,4]);\n}\n" = true :=
  by kernel_rfl

theorem mapping : accepted true "for(let ctor of ctors){const rab=CreateResizableArrayBuffer(3*ctor.BYTES_PER_ELEMENT,8*ctor.BYTES_PER_ELEMENT);const fixedLength=new ctor(rab,0,3);const fixedLengthWithOffset=new ctor(rab,1*ctor.BYTES_PER_ELEMENT,1);const lengthTracking=new ctor(rab,0);const lengthTrackingWithOffset=new ctor(rab,1*ctor.BYTES_PER_ELEMENT);const taWrite=new ctor(rab);\nfor(let i=0;i<3;++i){taWrite[i]=MayNeedBigInt(taWrite,2*i);}\nfunction MapGatherCompare(array){const values=[];function GatherValues(n,ix){assert.sameValue(ix,values.length);values.push(n);if(typeof n=='bigint'){return n+1n;}return n+1;}const newValues=Array.prototype.map.call(array,GatherValues);for(let i=0;i<values.length;++i){if(typeof values[i]=='bigint'){assert.sameValue(values[i]+1n,newValues[i]);}else{assert.sameValue(values[i]+1,newValues[i]);}}return ToNumbers(values);}\nassert.compareArray(MapGatherCompare(lengthTrackingWithOffset),[2,4]);\n}\n" = true :=
  by kernel_rfl

theorem folding : accepted true "for(let ctor of ctors){const rab=CreateResizableArrayBuffer(3*ctor.BYTES_PER_ELEMENT,8*ctor.BYTES_PER_ELEMENT);const fixedLength=new ctor(rab,0,3);const fixedLengthWithOffset=new ctor(rab,1*ctor.BYTES_PER_ELEMENT,1);const lengthTracking=new ctor(rab,0);const lengthTrackingWithOffset=new ctor(rab,1*ctor.BYTES_PER_ELEMENT);const taWrite=new ctor(rab);\nfor(let i=0;i<3;++i){taWrite[i]=MayNeedBigInt(taWrite,2*i);}\nfunction ReduceRightCollecting(array){const reduceRightValues=[];Array.prototype.reduceRight.call(array,(acc,n)=>{reduceRightValues.push(n);},'initial value');reduceRightValues.reverse();return ToNumbers(reduceRightValues);}\nassert.compareArray(ReduceRightCollecting(fixedLength),[0,2,4]);\n}\n" = true :=
  by kernel_rfl

theorem regrowth : accepted true "for(let ctor of ctors){const rab=CreateResizableArrayBuffer(3*ctor.BYTES_PER_ELEMENT,8*ctor.BYTES_PER_ELEMENT);const fixedLength=new ctor(rab,0,3);const fixedLengthWithOffset=new ctor(rab,1*ctor.BYTES_PER_ELEMENT,1);const lengthTracking=new ctor(rab,0);const lengthTrackingWithOffset=new ctor(rab,1*ctor.BYTES_PER_ELEMENT);const taWrite=new ctor(rab);\nfor(let i=0;i<3;++i){taWrite[i]=MayNeedBigInt(taWrite,2*i);}\nfunction Collect(array){const forEachValues=[];Array.prototype.forEach.call(array,n=>{forEachValues.push(n);});return ToNumbers(forEachValues);}\nrab.resize(0);\nrab.resize(3*ctor.BYTES_PER_ELEMENT);\nassert.compareArray(Collect(fixedLength),[0,0,0]);\n}\n" = true :=
  by kernel_rfl

theorem staleData : accepted true "for(let ctor of ctors){const rab=CreateResizableArrayBuffer(3*ctor.BYTES_PER_ELEMENT,8*ctor.BYTES_PER_ELEMENT);const fixedLength=new ctor(rab,0,3);const fixedLengthWithOffset=new ctor(rab,1*ctor.BYTES_PER_ELEMENT,1);const lengthTracking=new ctor(rab,0);const lengthTrackingWithOffset=new ctor(rab,1*ctor.BYTES_PER_ELEMENT);const taWrite=new ctor(rab);\nfor(let i=0;i<3;++i){taWrite[i]=MayNeedBigInt(taWrite,2*i);}\nfunction Collect(array){const forEachValues=[];Array.prototype.forEach.call(array,n=>{forEachValues.push(n);});return ToNumbers(forEachValues);}\nrab.resize(0);\nrab.resize(3*ctor.BYTES_PER_ELEMENT);\nassert.compareArray(Collect(fixedLength),[0,2,4]);\n}\n" = false :=
  by kernel_rfl

theorem missingBinding : accepted false "for(let ctor of ctors){const rab=CreateResizableArrayBuffer(3*ctor.BYTES_PER_ELEMENT,8*ctor.BYTES_PER_ELEMENT);const fixedLength=new ctor(rab,0,3);const fixedLengthWithOffset=new ctor(rab,1*ctor.BYTES_PER_ELEMENT,1);const lengthTracking=new ctor(rab,0);const lengthTrackingWithOffset=new ctor(rab,1*ctor.BYTES_PER_ELEMENT);const taWrite=new ctor(rab);\nfor(let i=0;i<3;++i){taWrite[i]=MayNeedBigInt(taWrite,2*i);}\n\nassert.sameValue(Number(Array.prototype.find.call(fixedLength,isTwoOrFour)),2);\nrab.resize(1*ctor.BYTES_PER_ELEMENT);\nassert.sameValue(Array.prototype.findIndex.call(fixedLength,isTwoOrFour),-1);\nrab.resize(3*ctor.BYTES_PER_ELEMENT);\ntaWrite[1]=MayNeedBigInt(taWrite,2);\nassert.sameValue(Array.prototype.findLastIndex.call(lengthTracking,isTwoOrFour),1);\n}\n" = false :=
  by kernel_rfl

theorem duplicate : accepted false "for(let ctor of ctors){const rab=CreateResizableArrayBuffer(3*ctor.BYTES_PER_ELEMENT,8*ctor.BYTES_PER_ELEMENT);const fixedLength=new ctor(rab,0,3);const fixedLengthWithOffset=new ctor(rab,1*ctor.BYTES_PER_ELEMENT,1);const lengthTracking=new ctor(rab,0);const lengthTrackingWithOffset=new ctor(rab,1*ctor.BYTES_PER_ELEMENT);const taWrite=new ctor(rab);\nfor(let i=0;i<3;++i){taWrite[i]=MayNeedBigInt(taWrite,2*i);}\nfunction isTwoOrFour(n){return n==2||n==4;}\nfunction isTwoOrFour(n){return n==2||n==4;}\nassert.sameValue(Number(Array.prototype.find.call(fixedLength,isTwoOrFour)),2);\nrab.resize(1*ctor.BYTES_PER_ELEMENT);\nassert.sameValue(Array.prototype.findIndex.call(fixedLength,isTwoOrFour),-1);\nrab.resize(3*ctor.BYTES_PER_ELEMENT);\ntaWrite[1]=MayNeedBigInt(taWrite,2);\nassert.sameValue(Array.prototype.findLastIndex.call(lengthTracking,isTwoOrFour),1);\n}\n" = false :=
  by kernel_rfl

theorem wrongWrite : accepted false "for(let ctor of ctors){const rab=CreateResizableArrayBuffer(3*ctor.BYTES_PER_ELEMENT,8*ctor.BYTES_PER_ELEMENT);const fixedLength=new ctor(rab,0,3);const fixedLengthWithOffset=new ctor(rab,1*ctor.BYTES_PER_ELEMENT,1);const lengthTracking=new ctor(rab,0);const lengthTrackingWithOffset=new ctor(rab,1*ctor.BYTES_PER_ELEMENT);const taWrite=new ctor(rab);\nfor(let i=0;i<3;++i){taWrite[i]=MayNeedBigInt(taWrite,2*i);}\nfunction isTwoOrFour(n){return n==2||n==4;}\nassert.sameValue(Number(Array.prototype.find.call(fixedLength,isTwoOrFour)),2);\nrab.resize(1*ctor.BYTES_PER_ELEMENT);\nassert.sameValue(Array.prototype.findIndex.call(fixedLength,isTwoOrFour),-1);\nrab.resize(3*ctor.BYTES_PER_ELEMENT);\ntaWrite[3]=MayNeedBigInt(taWrite,2);\nassert.sameValue(Array.prototype.findLastIndex.call(lengthTracking,isTwoOrFour),1);\n}\n" = false :=
  by kernel_rfl

theorem notReversed : accepted true "for(let ctor of ctors){const rab=CreateResizableArrayBuffer(3*ctor.BYTES_PER_ELEMENT,8*ctor.BYTES_PER_ELEMENT);const fixedLength=new ctor(rab,0,3);const fixedLengthWithOffset=new ctor(rab,1*ctor.BYTES_PER_ELEMENT,1);const lengthTracking=new ctor(rab,0);const lengthTrackingWithOffset=new ctor(rab,1*ctor.BYTES_PER_ELEMENT);const taWrite=new ctor(rab);\nfor(let i=0;i<3;++i){taWrite[i]=MayNeedBigInt(taWrite,2*i);}\nfunction ReduceRightCollecting(array){const reduceRightValues=[];Array.prototype.reduceRight.call(array,(acc,n)=>{reduceRightValues.push(n);},'initial value');return ToNumbers(reduceRightValues);}\nassert.compareArray(ReduceRightCollecting(fixedLength),[0,2,4]);\n}\n" = false :=
  by kernel_rfl

theorem changedBigint : accepted true "for(let ctor of ctors){const rab=CreateResizableArrayBuffer(3*ctor.BYTES_PER_ELEMENT,8*ctor.BYTES_PER_ELEMENT);const fixedLength=new ctor(rab,0,3);const fixedLengthWithOffset=new ctor(rab,1*ctor.BYTES_PER_ELEMENT,1);const lengthTracking=new ctor(rab,0);const lengthTrackingWithOffset=new ctor(rab,1*ctor.BYTES_PER_ELEMENT);const taWrite=new ctor(rab);\nfor(let i=0;i<3;++i){taWrite[i]=MayNeedBigInt(taWrite,2*i);}\nfunction MapGatherCompare(array){const values=[];function GatherValues(n,ix){assert.sameValue(ix,values.length);values.push(n);if(typeof n=='bigint'){return n+1;}return n+1;}const newValues=Array.prototype.map.call(array,GatherValues);for(let i=0;i<values.length;++i){if(typeof values[i]=='bigint'){assert.sameValue(values[i]+1n,newValues[i]);}else{assert.sameValue(values[i]+1,newValues[i]);}}return ToNumbers(values);}\nassert.compareArray(MapGatherCompare(lengthTrackingWithOffset),[2,4]);\n}\n" = false :=
  by kernel_rfl

theorem wrongHelper : accepted false "for(let ctor of ctors){const rab=CreateResizableArrayBuffer(3*ctor.BYTES_PER_ELEMENT,8*ctor.BYTES_PER_ELEMENT);const fixedLength=new ctor(rab,0,3);const fixedLengthWithOffset=new ctor(rab,1*ctor.BYTES_PER_ELEMENT,1);const lengthTracking=new ctor(rab,0);const lengthTrackingWithOffset=new ctor(rab,1*ctor.BYTES_PER_ELEMENT);const taWrite=new ctor(rab);\nfor(let i=0;i<3;++i){taWrite[i]=MayNeedBigInt(taWrite,2*i);}\nfunction MapGatherCompare(array){const values=[];function GatherValues(n,ix){assert.sameValue(ix,values.length);values.push(n);if(typeof n=='bigint'){return n+1n;}return n+1;}const newValues=Array.prototype.map.call(array,GatherValues);for(let i=0;i<values.length;++i){if(typeof values[i]=='bigint'){assert.sameValue(values[i]+1n,newValues[i]);}else{assert.sameValue(values[i]+1,newValues[i]);}}return ToNumbers(values);}\nassert.compareArray(MapGatherCompare(lengthTrackingWithOffset),[2,4]);\n}\n" = false :=
  by kernel_rfl

theorem rawMismatch : accepted true "for(let ctor of ctors){const rab=CreateResizableArrayBuffer(3*ctor.BYTES_PER_ELEMENT,8*ctor.BYTES_PER_ELEMENT);const fixedLength=new ctor(rab,0,3);const fixedLengthWithOffset=new ctor(rab,1*ctor.BYTES_PER_ELEMENT,1);const lengthTracking=new ctor(rab,0);const lengthTrackingWithOffset=new ctor(rab,1*ctor.BYTES_PER_ELEMENT);const taWrite=new ctor(rab);\nfor(let i=0;i<3;++i){taWrite[i]=MayNeedBigInt(taWrite,2*i);}\nfunction isEven(n){return n!=undefined&&Number(n)%2==0;}\nassert.compareArray(Array.prototype.filter.call(fixedLength,isEven),[0,2,4]);\n}\n" = false :=
  by kernel_rfl

theorem wrongIndex : accepted false "for(let ctor of ctors){const rab=CreateResizableArrayBuffer(3*ctor.BYTES_PER_ELEMENT,8*ctor.BYTES_PER_ELEMENT);const fixedLength=new ctor(rab,0,3);const fixedLengthWithOffset=new ctor(rab,1*ctor.BYTES_PER_ELEMENT,1);const lengthTracking=new ctor(rab,0);const lengthTrackingWithOffset=new ctor(rab,1*ctor.BYTES_PER_ELEMENT);const taWrite=new ctor(rab);\nfor(let i=0;i<3;++i){taWrite[i]=MayNeedBigInt(taWrite,2*i);}\nfunction isTwoOrFour(n){return n==2||n==4;}\nassert.sameValue(Number(Array.prototype.find.call(fixedLength,isTwoOrFour)),2);\nrab.resize(1*ctor.BYTES_PER_ELEMENT);\nassert.sameValue(Array.prototype.findIndex.call(fixedLength,isTwoOrFour),-1);\nrab.resize(3*ctor.BYTES_PER_ELEMENT);\ntaWrite[1]=MayNeedBigInt(taWrite,2);\nassert.sameValue(Array.prototype.findLastIndex.call(lengthTracking,isTwoOrFour),2);\n}\n" = false :=
  by kernel_rfl
end JsProof.Test262.IteratorStable
