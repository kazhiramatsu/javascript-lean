import Test262IteratorResizeEditStage
import Test262Reflexivity

/-!
Independent views and phase-change controls.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorResizeEdit
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open TypedArrays (Element)
open DataViews (zeros)
open Resizable (Block)
open TypedArrayResize (format)
open IteratorResize (Buffer Region Name Image owner extent)
open IteratorResizeCallback (emitted cells concrete atIndex)
open IteratorStable (Rule Write Mutation Setup)
open KeyedTable.Read (take text word datum Reader Atom number)
open IteratorResize.Read (nat name width)
open Assign (lengthKey indexKey)
open IteratorResizeCallback (normalize)
open IteratorResizeCallback.Read (same compare items)
open IteratorRegrow (Views)
open IteratorResize (span)
open IteratorStable (setCell)
open ForOf.Resize (scalar conversion load)
open TypedArrays (SetRead)

set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.IteratorResizeEdit.lexAll
#print axioms JsProof.Test262.IteratorResizeEdit.parse
#print axioms JsProof.Test262.IteratorResizeEdit.verify
#print axioms JsProof.Test262.IteratorResizeEdit.twenty
#print axioms JsProof.Test262.IteratorResizeEdit.bound
#print axioms JsProof.Test262.IteratorResizeEdit.exact
#print axioms JsProof.Test262.IteratorResizeEdit.written
#print axioms JsProof.Test262.IteratorResizeEdit.length
#print axioms JsProof.Test262.IteratorResizeEdit.has
#print axioms JsProof.Test262.IteratorResizeEdit.read
#print axioms JsProof.Test262.IteratorResizeEdit.Changes.same
#print axioms JsProof.Test262.IteratorResizeEdit.Changes.compose
#print axioms JsProof.Test262.IteratorResizeEdit.Preserves.returned
#print axioms JsProof.Test262.IteratorResizeEdit.Preserves.reject
#print axioms JsProof.Test262.IteratorResizeEdit.Preserves.read
#print axioms JsProof.Test262.IteratorResizeEdit.Preserves.thenDo
#print axioms JsProof.Test262.IteratorResizeEdit.putAddress
#print axioms JsProof.Test262.IteratorResizeEdit.putOk
#print axioms JsProof.Test262.IteratorResizeEdit.probeOk
#print axioms JsProof.Test262.IteratorResizeEdit.editOk
#print axioms JsProof.Test262.IteratorResizeEdit.pairOk
#print axioms JsProof.Test262.IteratorResizeEdit.actionOk
#print axioms JsProof.Test262.IteratorResizeEdit.sequence
#print axioms JsProof.Test262.IteratorResizeEdit.size
#print axioms JsProof.Test262.IteratorResizeEdit.measured
#print axioms JsProof.Test262.IteratorResizeEdit.prepared
#print axioms JsProof.Test262.IteratorResizeEdit.effect
#print axioms JsProof.Test262.IteratorResizeEdit.widths
#print axioms JsProof.Test262.IteratorResizeEdit.division
#print axioms JsProof.Test262.IteratorResizeEdit.count
#print axioms JsProof.Test262.IteratorResizeEdit.compared
#print axioms JsProof.Test262.IteratorResizeEdit.matched
#print axioms JsProof.Test262.IteratorResizeEdit.gathered
#print axioms JsProof.Test262.IteratorResizeEdit.width
#print axioms JsProof.Test262.IteratorResizeEdit.shifted
#print axioms JsProof.Test262.IteratorResizeEdit.transfer
#print axioms JsProof.Test262.IteratorResizeEdit.changed
#print axioms JsProof.Test262.IteratorResizeEdit.observed
#print axioms JsProof.Test262.IteratorResizeEdit.runs
#print axioms JsProof.Test262.IteratorResizeEdit.transition
#print axioms JsProof.Test262.IteratorResizeEdit.steps
#print axioms JsProof.Test262.IteratorResizeEdit.sound
#print axioms JsProof.Test262.IteratorResizeEdit.passBoth
#print axioms JsProof.Test262.IteratorResizeEdit.Staged.stop
#print axioms JsProof.Test262.IteratorResizeEdit.Staged.more
#print axioms JsProof.Test262.IteratorResizeEdit.Staged.checked
#print axioms JsProof.Test262.IteratorResizeEdit.Staged.passBoth

def sample (s : String) :=
  match lexAll s with
  | .ok ts => (parse ts).any verify
  | _ => false

theorem overlap : sample "const ArrayCopyWithinHelper=(ta,...rest)=>{Array.prototype.copyWithin.call(ta,...rest);};\nfor(let ctor of ctors){const rab=CreateResizableArrayBuffer(3*ctor.BYTES_PER_ELEMENT,8*ctor.BYTES_PER_ELEMENT);const fixedLength=new ctor(rab,0,3);const fixedLengthWithOffset=new ctor(rab,1*ctor.BYTES_PER_ELEMENT,1);const lengthTracking=new ctor(rab,0);const lengthTrackingWithOffset=new ctor(rab,1*ctor.BYTES_PER_ELEMENT);const taWrite=new ctor(rab);\nfor(let i=0;i<3;++i){taWrite[i]=MayNeedBigInt(taWrite,2*i);}\nArrayCopyWithinHelper(fixedLength,1,0,2);\nassert.compareArray(ToNumbers(lengthTracking),[0,0,2]);\n}\n" = true := by kernel_rfl
#print axioms JsProof.Test262.IteratorResizeEdit.overlap

theorem reversed : sample "for(let ctor of ctors){const rab=CreateResizableArrayBuffer(3*ctor.BYTES_PER_ELEMENT,8*ctor.BYTES_PER_ELEMENT);const fixedLength=new ctor(rab,0,3);const fixedLengthWithOffset=new ctor(rab,1*ctor.BYTES_PER_ELEMENT,1);const lengthTracking=new ctor(rab,0);const lengthTrackingWithOffset=new ctor(rab,1*ctor.BYTES_PER_ELEMENT);const wholeArrayView=new ctor(rab);function WriteData(){for(let i=0;i<wholeArrayView.length;++i){wholeArrayView[i]=MayNeedBigInt(wholeArrayView,2*i);}}\nWriteData();\nArray.prototype.reverse.call(lengthTrackingWithOffset);\nassert.compareArray(ToNumbers(wholeArrayView),[0,4,2]);\nrab.resize(1*ctor.BYTES_PER_ELEMENT);\nArray.prototype.reverse.call(fixedLength);\nassert.compareArray(ToNumbers(wholeArrayView),[0]);\n}\n" = true := by kernel_rfl
#print axioms JsProof.Test262.IteratorResizeEdit.reversed

theorem filled : sample "function ReadDataFromBuffer(ab,ctor){let result=[];const ta=new ctor(ab,0,ab.byteLength/ctor.BYTES_PER_ELEMENT);for(let item of ta){result.push(Number(item));}return result;}\nfunction ArrayFillHelper(ta,n,start,end){if(ta instanceof BigInt64Array||ta instanceof BigUint64Array){Array.prototype.fill.call(ta,BigInt(n),start,end);}else{Array.prototype.fill.call(ta,n,start,end);}}\nfor(let ctor of ctors){const rab=CreateResizableArrayBuffer(3*ctor.BYTES_PER_ELEMENT,8*ctor.BYTES_PER_ELEMENT);const fixedLength=new ctor(rab,0,3);const fixedLengthWithOffset=new ctor(rab,1*ctor.BYTES_PER_ELEMENT,1);const lengthTracking=new ctor(rab,0);const lengthTrackingWithOffset=new ctor(rab,1*ctor.BYTES_PER_ELEMENT);\nArrayFillHelper(lengthTracking,20);\nArrayFillHelper(fixedLength,3,0,1);\nassert.compareArray(ReadDataFromBuffer(rab,ctor),[3,20,20]);\n}\n" = true := by kernel_rfl
#print axioms JsProof.Test262.IteratorResizeEdit.filled

theorem leftToRight : sample "const ArrayCopyWithinHelper=(ta,...rest)=>{Array.prototype.copyWithin.call(ta,...rest);};\nfor(let ctor of ctors){const rab=CreateResizableArrayBuffer(3*ctor.BYTES_PER_ELEMENT,8*ctor.BYTES_PER_ELEMENT);const fixedLength=new ctor(rab,0,3);const fixedLengthWithOffset=new ctor(rab,1*ctor.BYTES_PER_ELEMENT,1);const lengthTracking=new ctor(rab,0);const lengthTrackingWithOffset=new ctor(rab,1*ctor.BYTES_PER_ELEMENT);const taWrite=new ctor(rab);\nfor(let i=0;i<3;++i){taWrite[i]=MayNeedBigInt(taWrite,2*i);}\nArrayCopyWithinHelper(fixedLength,1,0,2);\nassert.compareArray(ToNumbers(lengthTracking),[0,0,0]);\n}\n" = false := by kernel_rfl
#print axioms JsProof.Test262.IteratorResizeEdit.leftToRight

theorem stale : sample "for(let ctor of ctors){const rab=CreateResizableArrayBuffer(3*ctor.BYTES_PER_ELEMENT,8*ctor.BYTES_PER_ELEMENT);const fixedLength=new ctor(rab,0,3);const fixedLengthWithOffset=new ctor(rab,1*ctor.BYTES_PER_ELEMENT,1);const lengthTracking=new ctor(rab,0);const lengthTrackingWithOffset=new ctor(rab,1*ctor.BYTES_PER_ELEMENT);const wholeArrayView=new ctor(rab);function WriteData(){for(let i=0;i<wholeArrayView.length;++i){wholeArrayView[i]=MayNeedBigInt(wholeArrayView,2*i);}}\nWriteData();\nArray.prototype.reverse.call(lengthTrackingWithOffset);\nassert.compareArray(ToNumbers(wholeArrayView),[0,2,4]);\nrab.resize(1*ctor.BYTES_PER_ELEMENT);\nArray.prototype.reverse.call(fixedLength);\nassert.compareArray(ToNumbers(wholeArrayView),[0]);\n}\n" = false := by kernel_rfl
#print axioms JsProof.Test262.IteratorResizeEdit.stale

theorem gap : sample "function ReadDataFromBuffer(ab,ctor){let result=[];const ta=new ctor(ab,0,ab.byteLength/ctor.BYTES_PER_ELEMENT);for(let item of ta){result.push(Number(item));}return result;}\nfunction ArrayFillHelper(ta,n,start,end){if(ta instanceof BigInt64Array||ta instanceof BigUint64Array){Array.prototype.fill.call(ta,BigInt(n),start,end);}else{Array.prototype.fill.call(ta,n,start,end);}}\nfor(let ctor of ctors){const rab=CreateResizableArrayBuffer(3*ctor.BYTES_PER_ELEMENT,8*ctor.BYTES_PER_ELEMENT);const fixedLength=new ctor(rab,0,3);const fixedLengthWithOffset=new ctor(rab,1*ctor.BYTES_PER_ELEMENT,1);const lengthTracking=new ctor(rab,0);const lengthTrackingWithOffset=new ctor(rab,1*ctor.BYTES_PER_ELEMENT);\nArrayFillHelper(lengthTracking,20);\nArrayFillHelper(fixedLength,3,0,1);\nassert.compareArray(ReadDataFromBuffer(rab,ctor),[3,20,0]);\n}\n" = false := by kernel_rfl
#print axioms JsProof.Test262.IteratorResizeEdit.gap

theorem binding : sample "for(let ctor of ctors){const rab=CreateResizableArrayBuffer(3*ctor.BYTES_PER_ELEMENT,8*ctor.BYTES_PER_ELEMENT);const fixedLength=new ctor(rab,0,3);const fixedLengthWithOffset=new ctor(rab,1*ctor.BYTES_PER_ELEMENT,1);const lengthTracking=new ctor(rab,0);const lengthTrackingWithOffset=new ctor(rab,1*ctor.BYTES_PER_ELEMENT);const wholeArrayView=new ctor(rab);function WriteData(){for(let i=0;i<wholeArrayView.length;++i){wholeArrayView[i]=MayNeedBigInt(wholeArrayView,2*i);}}\nArrayFillHelper(fixedLength,5);\nArray.prototype.reverse.call(lengthTrackingWithOffset);\nassert.compareArray(ToNumbers(wholeArrayView),[0,4,2]);\nrab.resize(1*ctor.BYTES_PER_ELEMENT);\nArray.prototype.reverse.call(fixedLength);\nassert.compareArray(ToNumbers(wholeArrayView),[0]);\n}\n" = false := by kernel_rfl
#print axioms JsProof.Test262.IteratorResizeEdit.binding

theorem badRest : sample "const ArrayCopyWithinHelper=(ta,.. .rest)=>{Array.prototype.copyWithin.call(ta,...rest);};\nfor(let ctor of ctors){const rab=CreateResizableArrayBuffer(3*ctor.BYTES_PER_ELEMENT,8*ctor.BYTES_PER_ELEMENT);const fixedLength=new ctor(rab,0,3);const fixedLengthWithOffset=new ctor(rab,1*ctor.BYTES_PER_ELEMENT,1);const lengthTracking=new ctor(rab,0);const lengthTrackingWithOffset=new ctor(rab,1*ctor.BYTES_PER_ELEMENT);const taWrite=new ctor(rab);\nfor(let i=0;i<3;++i){taWrite[i]=MayNeedBigInt(taWrite,2*i);}\nArrayCopyWithinHelper(fixedLength,1,0,2);\nassert.compareArray(ToNumbers(lengthTracking),[0,0,2]);\n}\n" = false := by kernel_rfl
#print axioms JsProof.Test262.IteratorResizeEdit.badRest

theorem returnLine : sample "function ReadDataFromBuffer(ab,ctor){let result=[];const ta=new ctor(ab,0,ab.byteLength/ctor.BYTES_PER_ELEMENT);for(let item of ta){result.push(Number(item));}return\nresult;}\nfunction ArrayFillHelper(ta,n,start,end){if(ta instanceof BigInt64Array||ta instanceof BigUint64Array){Array.prototype.fill.call(ta,BigInt(n),start,end);}else{Array.prototype.fill.call(ta,n,start,end);}}\nfor(let ctor of ctors){const rab=CreateResizableArrayBuffer(3*ctor.BYTES_PER_ELEMENT,8*ctor.BYTES_PER_ELEMENT);const fixedLength=new ctor(rab,0,3);const fixedLengthWithOffset=new ctor(rab,1*ctor.BYTES_PER_ELEMENT,1);const lengthTracking=new ctor(rab,0);const lengthTrackingWithOffset=new ctor(rab,1*ctor.BYTES_PER_ELEMENT);\nArrayFillHelper(lengthTracking,20);\nArrayFillHelper(fixedLength,3,0,1);\nassert.compareArray(ReadDataFromBuffer(rab,ctor),[3,20,20]);\n}\n" = false := by kernel_rfl
#print axioms JsProof.Test262.IteratorResizeEdit.returnLine
end JsProof.Test262.IteratorResizeEdit
