import Test262IteratorRegrow
import Test262Reflexivity

/-!
Synthetic grammar and semantic controls. All positive and negative
checks use kernel reduction on examples independent of the upstream suite.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorRegrow
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 4800000
set_option exponentiation.threshold 4096

#print axioms JsProof.Objects.Iteration.Dense.empty
#print axioms JsProof.Objects.Iteration.Dense.Ready.available
#print axioms JsProof.Objects.Iteration.Dense.create
#print axioms JsProof.Objects.Iteration.Dense.Ready.more
#print axioms JsProof.Objects.Iteration.Dense.Ready.writable
#print axioms JsProof.Objects.Iteration.Dense.Ready.put
#print axioms JsProof.Objects.Iteration.Dense.Ready.finish
#print axioms JsProof.Objects.Iteration.Dense.Ready.final
#print axioms JsProof.Objects.Iteration.Dense.beyond
#print axioms JsProof.Objects.Iteration.Dense.Ready.stream
#print axioms JsProof.Objects.Iteration.Dense.materialize
#print axioms JsProof.Objects.Iteration.Dense.unique
#print axioms JsProof.Test262.IteratorRegrow.started
#print axioms JsProof.Test262.IteratorRegrow.unchanged
#print axioms JsProof.Test262.IteratorRegrow.collected
#print axioms JsProof.Test262.IteratorRegrow.raised
#print axioms JsProof.Test262.IteratorRegrow.transition
#print axioms JsProof.Test262.IteratorRegrow.steps
#print axioms JsProof.Test262.IteratorRegrow.listed
#print axioms JsProof.Test262.IteratorRegrow.run_iff
#print axioms JsProof.Test262.IteratorRegrow.check_iff
#print axioms JsProof.Test262.IteratorRegrow.Passed.unique
#print axioms JsProof.Test262.IteratorRegrow.passBoth
#print axioms JsProof.Test262.IteratorRegrow.lexAll
#print axioms JsProof.Test262.IteratorRegrow.parse
#print axioms JsProof.Test262.IteratorRegrow.Program.both

def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).any Program.both
  | _ => false

theorem stepwise : accepted "for(let ctor of ctors){const rab=CreateResizableArrayBuffer(3*ctor.BYTES_PER_ELEMENT,8*ctor.BYTES_PER_ELEMENT);const fixedLength=new ctor(rab,0,3);const fixedLengthWithOffset=new ctor(rab,1*ctor.BYTES_PER_ELEMENT,1);const lengthTracking=new ctor(rab,0);const lengthTrackingWithOffset=new ctor(rab,1*ctor.BYTES_PER_ELEMENT);const taWrite=new ctor(rab);for(let i=0;i<3;++i){taWrite[i]=MayNeedBigInt(taWrite,2*i);}assert.compareArray(Array.from(Array.prototype.keys.call(fixedLength)),[0,1,2]);rab.resize(1*ctor.BYTES_PER_ELEMENT);Array.prototype.keys.call(fixedLength);assert.throws(TypeError,()=>{Array.from(Array.prototype.keys.call(fixedLength));});assert.compareArray(Array.from(Array.prototype.keys.call(lengthTrackingWithOffset)),[]);}" = true :=
  by kernel_rfl

theorem discard : accepted "function IteratorToNumbers(iterator){const result=[];for(let value of iterator){result.push(Number(value));}return result;}for(let ctor of ctors){const rab=CreateResizableArrayBuffer(3*ctor.BYTES_PER_ELEMENT,8*ctor.BYTES_PER_ELEMENT);const fixedLength=new ctor(rab,0,3);const fixedLengthWithOffset=new ctor(rab,1*ctor.BYTES_PER_ELEMENT,1);const lengthTracking=new ctor(rab,0);const lengthTrackingWithOffset=new ctor(rab,1*ctor.BYTES_PER_ELEMENT);const taWrite=new ctor(rab);for(let i=0;i<3;++i){taWrite[i]=MayNeedBigInt(taWrite,2*i);}rab.resize(1*ctor.BYTES_PER_ELEMENT);rab.resize(4*ctor.BYTES_PER_ELEMENT);assert.compareArray(IteratorToNumbers(Array.prototype.values.call(lengthTracking)),[0,0,0,0]);for(let i=0;i<4;++i){taWrite[i]=MayNeedBigInt(taWrite,2*i);}assert.compareArray(IteratorToNumbers(Array.prototype.values.call(lengthTrackingWithOffset)),[2,4,6]);}" = true :=
  by kernel_rfl

theorem nested : accepted "function ArrayEntriesHelper(ta){return Array.prototype.entries.call(ta);}function ValuesFromArrayEntries(ta){let result=[];let expectedKey=0;for(let [key,value] of Array.prototype.entries.call(ta)){assert.sameValue(key,expectedKey,'k');++expectedKey;result.push(Number(value));} return result;}for(let ctor of ctors){const rab=CreateResizableArrayBuffer(3*ctor.BYTES_PER_ELEMENT,8*ctor.BYTES_PER_ELEMENT);const fixedLength=new ctor(rab,0,3);const fixedLengthWithOffset=new ctor(rab,1*ctor.BYTES_PER_ELEMENT,1);const lengthTracking=new ctor(rab,0);const lengthTrackingWithOffset=new ctor(rab,1*ctor.BYTES_PER_ELEMENT);const taWrite=new ctor(rab);for(let i=0;i<3;++i){taWrite[i]=MayNeedBigInt(taWrite,2*i);}assert.compareArray(ValuesFromArrayEntries(fixedLengthWithOffset),[2]);rab.resize(0);assert.compareArray(ValuesFromArrayEntries(lengthTracking),[]);assert.throws(TypeError,()=>{Array.from(ArrayEntriesHelper(lengthTrackingWithOffset));});rab.resize(2*ctor.BYTES_PER_ELEMENT);assert.compareArray(ValuesFromArrayEntries(fixedLengthWithOffset),[0]);}" = true :=
  by kernel_rfl

theorem wrongIndex : accepted "for(let ctor of ctors){const rab=CreateResizableArrayBuffer(3*ctor.BYTES_PER_ELEMENT,8*ctor.BYTES_PER_ELEMENT);const fixedLength=new ctor(rab,0,3);const fixedLengthWithOffset=new ctor(rab,1*ctor.BYTES_PER_ELEMENT,1);const lengthTracking=new ctor(rab,0);const lengthTrackingWithOffset=new ctor(rab,1*ctor.BYTES_PER_ELEMENT);const taWrite=new ctor(rab);for(let i=0;i<3;++i){taWrite[i]=MayNeedBigInt(taWrite,2*i);}assert.compareArray(Array.from(Array.prototype.keys.call(fixedLength)),[1,2,3]);rab.resize(1*ctor.BYTES_PER_ELEMENT);Array.prototype.keys.call(fixedLength);assert.throws(TypeError,()=>{Array.from(Array.prototype.keys.call(fixedLength));});assert.compareArray(Array.from(Array.prototype.keys.call(lengthTrackingWithOffset)),[]);}" = false :=
  by kernel_rfl

theorem offsetAtEnd : accepted "for(let ctor of ctors){const rab=CreateResizableArrayBuffer(3*ctor.BYTES_PER_ELEMENT,8*ctor.BYTES_PER_ELEMENT);const fixedLength=new ctor(rab,0,3);const fixedLengthWithOffset=new ctor(rab,1*ctor.BYTES_PER_ELEMENT,1);const lengthTracking=new ctor(rab,0);const lengthTrackingWithOffset=new ctor(rab,1*ctor.BYTES_PER_ELEMENT);const taWrite=new ctor(rab);for(let i=0;i<3;++i){taWrite[i]=MayNeedBigInt(taWrite,2*i);}rab.resize(1*ctor.BYTES_PER_ELEMENT);assert.throws(TypeError,()=>{Array.from(Array.prototype.keys.call(lengthTrackingWithOffset));});}" = false :=
  by kernel_rfl

theorem resurrected : accepted "function IteratorToNumbers(iterator){const result=[];for(let value of iterator){result.push(Number(value));}return result;}for(let ctor of ctors){const rab=CreateResizableArrayBuffer(3*ctor.BYTES_PER_ELEMENT,8*ctor.BYTES_PER_ELEMENT);const fixedLength=new ctor(rab,0,3);const fixedLengthWithOffset=new ctor(rab,1*ctor.BYTES_PER_ELEMENT,1);const lengthTracking=new ctor(rab,0);const lengthTrackingWithOffset=new ctor(rab,1*ctor.BYTES_PER_ELEMENT);const taWrite=new ctor(rab);for(let i=0;i<3;++i){taWrite[i]=MayNeedBigInt(taWrite,2*i);}rab.resize(1*ctor.BYTES_PER_ELEMENT);rab.resize(4*ctor.BYTES_PER_ELEMENT);assert.compareArray(IteratorToNumbers(Array.prototype.values.call(lengthTracking)),[0,2,4,0]);for(let i=0;i<4;++i){taWrite[i]=MayNeedBigInt(taWrite,2*i);}assert.compareArray(IteratorToNumbers(Array.prototype.values.call(lengthTrackingWithOffset)),[2,4,6]);}" = false :=
  by kernel_rfl

theorem keySkip : accepted "function ArrayEntriesHelper(ta){return Array.prototype.entries.call(ta);}function ValuesFromArrayEntries(ta){let result=[];let expectedKey=1;for(let [key,value] of Array.prototype.entries.call(ta)){assert.sameValue(key,expectedKey,'k');++expectedKey;result.push(Number(value));} return result;}for(let ctor of ctors){const rab=CreateResizableArrayBuffer(3*ctor.BYTES_PER_ELEMENT,8*ctor.BYTES_PER_ELEMENT);const fixedLength=new ctor(rab,0,3);const fixedLengthWithOffset=new ctor(rab,1*ctor.BYTES_PER_ELEMENT,1);const lengthTracking=new ctor(rab,0);const lengthTrackingWithOffset=new ctor(rab,1*ctor.BYTES_PER_ELEMENT);const taWrite=new ctor(rab);for(let i=0;i<3;++i){taWrite[i]=MayNeedBigInt(taWrite,2*i);}assert.compareArray(ValuesFromArrayEntries(fixedLengthWithOffset),[2]);rab.resize(0);assert.compareArray(ValuesFromArrayEntries(lengthTracking),[]);assert.throws(TypeError,()=>{Array.from(ArrayEntriesHelper(lengthTrackingWithOffset));});rab.resize(2*ctor.BYTES_PER_ELEMENT);assert.compareArray(ValuesFromArrayEntries(fixedLengthWithOffset),[0]);}" = false :=
  by kernel_rfl

theorem lineBreak : accepted "function ArrayEntriesHelper(ta){return\nArray.prototype.entries.call(ta);}function ValuesFromArrayEntries(ta){let result=[];let expectedKey=0;for(let [key,value] of Array.prototype.entries.call(ta)){assert.sameValue(key,expectedKey,'k');++expectedKey;result.push(Number(value));} return result;}for(let ctor of ctors){const rab=CreateResizableArrayBuffer(3*ctor.BYTES_PER_ELEMENT,8*ctor.BYTES_PER_ELEMENT);const fixedLength=new ctor(rab,0,3);const fixedLengthWithOffset=new ctor(rab,1*ctor.BYTES_PER_ELEMENT,1);const lengthTracking=new ctor(rab,0);const lengthTrackingWithOffset=new ctor(rab,1*ctor.BYTES_PER_ELEMENT);const taWrite=new ctor(rab);for(let i=0;i<3;++i){taWrite[i]=MayNeedBigInt(taWrite,2*i);}assert.compareArray(ValuesFromArrayEntries(fixedLengthWithOffset),[2]);rab.resize(0);assert.compareArray(ValuesFromArrayEntries(lengthTracking),[]);assert.throws(TypeError,()=>{Array.from(ArrayEntriesHelper(lengthTrackingWithOffset));});rab.resize(2*ctor.BYTES_PER_ELEMENT);assert.compareArray(ValuesFromArrayEntries(fixedLengthWithOffset),[0]);}" = false :=
  by kernel_rfl

theorem wrongCall : accepted "for(let ctor of ctors){const rab=CreateResizableArrayBuffer(3*ctor.BYTES_PER_ELEMENT,8*ctor.BYTES_PER_ELEMENT);const fixedLength=new ctor(rab,0,3);const fixedLengthWithOffset=new ctor(rab,1*ctor.BYTES_PER_ELEMENT,1);const lengthTracking=new ctor(rab,0);const lengthTrackingWithOffset=new ctor(rab,1*ctor.BYTES_PER_ELEMENT);const taWrite=new ctor(rab);for(let i=0;i<3;++i){taWrite[i]=MayNeedBigInt(taWrite,2*i);}assert.compareArray(Array.from(Array.prototype.values.call(fixedLength)),[0,1,2]);rab.resize(1*ctor.BYTES_PER_ELEMENT);Array.prototype.keys.call(fixedLength);assert.throws(TypeError,()=>{Array.from(Array.prototype.keys.call(fixedLength));});assert.compareArray(Array.from(Array.prototype.keys.call(lengthTrackingWithOffset)),[]);}" = false :=
  by kernel_rfl

theorem trailing : accepted "function IteratorToNumbers(iterator){const result=[];for(let value of iterator){result.push(Number(value));}return result;}for(let ctor of ctors){const rab=CreateResizableArrayBuffer(3*ctor.BYTES_PER_ELEMENT,8*ctor.BYTES_PER_ELEMENT);const fixedLength=new ctor(rab,0,3);const fixedLengthWithOffset=new ctor(rab,1*ctor.BYTES_PER_ELEMENT,1);const lengthTracking=new ctor(rab,0);const lengthTrackingWithOffset=new ctor(rab,1*ctor.BYTES_PER_ELEMENT);const taWrite=new ctor(rab);for(let i=0;i<3;++i){taWrite[i]=MayNeedBigInt(taWrite,2*i);}rab.resize(1*ctor.BYTES_PER_ELEMENT);rab.resize(4*ctor.BYTES_PER_ELEMENT);assert.compareArray(IteratorToNumbers(Array.prototype.values.call(lengthTracking)),[0,0,0,0]);for(let i=0;i<4;++i){taWrite[i]=MayNeedBigInt(taWrite,2*i);}assert.compareArray(IteratorToNumbers(Array.prototype.values.call(lengthTrackingWithOffset)),[2,4,6]);}oops();" = false :=
  by kernel_rfl
end JsProof.Test262.IteratorRegrow
