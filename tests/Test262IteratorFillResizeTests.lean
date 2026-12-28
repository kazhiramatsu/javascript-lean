import Test262IteratorFillResize
import Test262Reflexivity

/-!
Independent views and phase-change controls.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorFillResize
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open TypedArrays (Element)
open DataViews (zeros)
open Resizable (Block)
open TypedArrayResize (format)
open IteratorResize (Buffer Region Name Image owner extent)
open IteratorResizeCallback (State Memory Plan initial emitted cells concrete)
open IteratorStable (Rule Write Mutation)
open IteratorSearch (Edit argument start update)
open KeyedTable.Read (take text word datum Reader Atom number)
open IteratorResize.Read (nat name width)
open Assign (lengthKey indexKey)
open IteratorResizeCallback (normalize)
open IteratorResizeCallback.Read (same compare items)
open TypedArrayWrite (Layout)
open IteratorResizeEdit (fixed gather gathered Gathered)

set_option maxHeartbeats 4800000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.IteratorFillResize.lexAll
#print axioms JsProof.Test262.IteratorFillResize.parse
#print axioms JsProof.Test262.IteratorFillResize.verify
#print axioms JsProof.Test262.IteratorFillResize.scalar_kind
#print axioms JsProof.Test262.IteratorFillResize.raw
#print axioms JsProof.Test262.IteratorFillResize.cast
#print axioms JsProof.Test262.IteratorFillResize.invalid
#print axioms JsProof.Test262.IteratorFillResize.set
#print axioms JsProof.Test262.IteratorFillResize.write
#print axioms JsProof.Test262.IteratorFillResize.Limits.first
#print axioms JsProof.Test262.IteratorFillResize.length
#print axioms JsProof.Test262.IteratorFillResize.measured
#print axioms JsProof.Test262.IteratorFillResize.lower
#print axioms JsProof.Test262.IteratorFillResize.upper
#print axioms JsProof.Test262.IteratorFillResize.bounds
#print axioms JsProof.Test262.IteratorFillResize.prepared
#print axioms JsProof.Test262.IteratorFillResize.executed
#print axioms JsProof.Test262.IteratorFillResize.complete
#print axioms JsProof.Test262.IteratorFillResize.sound
#print axioms JsProof.Test262.IteratorFillResize.passBoth
#print axioms JsProof.Test262.IteratorFillResize.Staged.passBoth

def sample (s : String) :=
  match lexAll s with
  | .ok ts => (parse ts).any verify
  | _ => false

theorem allSlots : sample "function ReadDataFromBuffer(ab,ctor){let result=[];const ta=new ctor(ab,0,ab.byteLength/ctor.BYTES_PER_ELEMENT);for(let item of ta){result.push(Number(item));}return result;}\nfunction ArrayFillHelper(ta,n,start,end){if(ta instanceof BigInt64Array||ta instanceof BigUint64Array){Array.prototype.fill.call(ta,BigInt(n),start,end);}else{Array.prototype.fill.call(ta,n,start,end);}}\nfor(let ctor of ctors){const rab=CreateResizableArrayBuffer(3*ctor.BYTES_PER_ELEMENT,8*ctor.BYTES_PER_ELEMENT);const fixedLength=new ctor(rab,0,3);const evil={valueOf:()=>{rab.resize(1*ctor.BYTES_PER_ELEMENT);return 7;}};ArrayFillHelper(fixedLength,evil,0,1);assert.compareArray(ReadDataFromBuffer(rab,ctor),[0]);}\nfor(let ctor of ctors){const rab=CreateResizableArrayBuffer(3*ctor.BYTES_PER_ELEMENT,8*ctor.BYTES_PER_ELEMENT);const fixedLength=new ctor(rab,0,3);const evil={valueOf:()=>{rab.resize(1*ctor.BYTES_PER_ELEMENT);return 0;}};ArrayFillHelper(fixedLength,7,evil,1);assert.compareArray(ReadDataFromBuffer(rab,ctor),[0]);}\nfor(let ctor of ctors){const rab=CreateResizableArrayBuffer(3*ctor.BYTES_PER_ELEMENT,8*ctor.BYTES_PER_ELEMENT);const fixedLength=new ctor(rab,0,3);const evil={valueOf:()=>{rab.resize(1*ctor.BYTES_PER_ELEMENT);return 1;}};ArrayFillHelper(fixedLength,7,0,evil);assert.compareArray(ReadDataFromBuffer(rab,ctor),[0]);}" = true := by kernel_rfl
#print axioms JsProof.Test262.IteratorFillResize.allSlots

theorem noWrite : sample "function ReadDataFromBuffer(ab,ctor){let result=[];const ta=new ctor(ab,0,ab.byteLength/ctor.BYTES_PER_ELEMENT);for(let item of ta){result.push(Number(item));}return result;}\nfunction ArrayFillHelper(ta,n,start,end){if(ta instanceof BigInt64Array||ta instanceof BigUint64Array){Array.prototype.fill.call(ta,BigInt(n),start,end);}else{Array.prototype.fill.call(ta,n,start,end);}}\nfor(let ctor of ctors){const rab=CreateResizableArrayBuffer(3*ctor.BYTES_PER_ELEMENT,8*ctor.BYTES_PER_ELEMENT);const fixedLength=new ctor(rab,0,3);const evil={valueOf:()=>{rab.resize(1*ctor.BYTES_PER_ELEMENT);return 7;}};ArrayFillHelper(fixedLength,evil,0,1);assert.compareArray(ReadDataFromBuffer(rab,ctor),[7]);}" = false := by kernel_rfl
#print axioms JsProof.Test262.IteratorFillResize.noWrite

theorem wide : sample "function ReadDataFromBuffer(ab,ctor){let result=[];const ta=new ctor(ab,0,ab.byteLength/ctor.BYTES_PER_ELEMENT);for(let item of ta){result.push(Number(item));}return result;}\nfunction ArrayFillHelper(ta,n,start,end){if(ta instanceof BigInt64Array||ta instanceof BigUint64Array){Array.prototype.fill.call(ta,BigInt(n),start,end);}else{Array.prototype.fill.call(ta,n,start,end);}}\nfor(let ctor of ctors){const rab=CreateResizableArrayBuffer(3*ctor.BYTES_PER_ELEMENT,8*ctor.BYTES_PER_ELEMENT);const fixedLength=new ctor(rab,0,3);const evil={valueOf:()=>{rab.resize(1*ctor.BYTES_PER_ELEMENT);return 7;}};ArrayFillHelper(fixedLength,evil,0,2);assert.compareArray(ReadDataFromBuffer(rab,ctor),[0]);}" = false := by kernel_rfl
#print axioms JsProof.Test262.IteratorFillResize.wide

theorem changedWitness : sample "function ReadDataFromBuffer(ab,ctor){let result=[];const ta=new ctor(ab,0,ab.byteLength/ctor.BYTES_PER_ELEMENT);for(let item of ta){result.push(Number(item));}return result;}\nfunction ArrayFillHelper(ta,n,start,end){if(ta instanceof BigInt64Array||ta instanceof BigUint64Array){Array.prototype.fill.call(ta,BigInt(n),start,end);}else{Array.prototype.fill.call(ta,n,start,end);}}\nfor(let ctor of ctors){const rab=CreateResizableArrayBuffer(3*ctor.BYTES_PER_ELEMENT,8*ctor.BYTES_PER_ELEMENT);const fixedLength=new ctor(rab,0,3);const evil={valueOf:()=>{rab.resize(3*ctor.BYTES_PER_ELEMENT);return 7;}};ArrayFillHelper(fixedLength,evil,0,1);assert.compareArray(ReadDataFromBuffer(rab,ctor),[0]);}" = false := by kernel_rfl
#print axioms JsProof.Test262.IteratorFillResize.changedWitness

theorem secondEffect : sample "function ReadDataFromBuffer(ab,ctor){let result=[];const ta=new ctor(ab,0,ab.byteLength/ctor.BYTES_PER_ELEMENT);for(let item of ta){result.push(Number(item));}return result;}\nfunction ArrayFillHelper(ta,n,start,end){if(ta instanceof BigInt64Array||ta instanceof BigUint64Array){Array.prototype.fill.call(ta,BigInt(n),start,end);}else{Array.prototype.fill.call(ta,n,start,end);}}\nfor(let ctor of ctors){const rab=CreateResizableArrayBuffer(3*ctor.BYTES_PER_ELEMENT,8*ctor.BYTES_PER_ELEMENT);const fixedLength=new ctor(rab,0,3);const evil={valueOf:()=>{rab.resize(1*ctor.BYTES_PER_ELEMENT);return 7;}};ArrayFillHelper(fixedLength,evil,evil,1);assert.compareArray(ReadDataFromBuffer(rab,ctor),[0]);}" = false := by kernel_rfl
#print axioms JsProof.Test262.IteratorFillResize.secondEffect

theorem badSource : sample "function ReadDataFromBuffer(ab,ctor){let result=[];const ta=new ctor(ab,0,ab.byteLength/ctor.BYTES_PER_ELEMENT);for(let item of ta){result.push(Number(item));}return result;}\nfunction ArrayFillHelper(ta,n,start,end){if(ta instanceof BigInt64Array||ta instanceof BigUint64Array){Array.prototype.fill.call(ta,BigInt(2),start,end);}else{Array.prototype.fill.call(ta,n,start,end);}}\nfor(let ctor of ctors){const rab=CreateResizableArrayBuffer(3*ctor.BYTES_PER_ELEMENT,8*ctor.BYTES_PER_ELEMENT);const fixedLength=new ctor(rab,0,3);const evil={valueOf:()=>{rab.resize(1*ctor.BYTES_PER_ELEMENT);return 7;}};ArrayFillHelper(fixedLength,evil,0,1);assert.compareArray(ReadDataFromBuffer(rab,ctor),[0]);}" = false := by kernel_rfl
#print axioms JsProof.Test262.IteratorFillResize.badSource
end JsProof.Test262.IteratorFillResize
