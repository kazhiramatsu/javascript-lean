import Test262IteratorResizeSlice
import Test262Reflexivity

/-!
Independent views and phase-change controls.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorResizeSlice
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
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.IteratorResizeSlice.lexAll
#print axioms JsProof.Test262.IteratorResizeSlice.parse
#print axioms JsProof.Test262.IteratorResizeSlice.verify
#print axioms JsProof.Test262.IteratorResizeSlice.seed_size
#print axioms JsProof.Test262.IteratorResizeSlice.seeded
#print axioms JsProof.Test262.IteratorResizeSlice.ready
#print axioms JsProof.Test262.IteratorResizeSlice.allocated
#print axioms JsProof.Test262.IteratorResizeSlice.length
#print axioms JsProof.Test262.IteratorResizeSlice.probe
#print axioms JsProof.Test262.IteratorResizeSlice.skipped
#print axioms JsProof.Test262.IteratorResizeSlice.copied
#print axioms JsProof.Test262.IteratorResizeSlice.connected
#print axioms JsProof.Test262.IteratorResizeSlice.converted
#print axioms JsProof.Test262.IteratorResizeSlice.short
#print axioms JsProof.Test262.IteratorResizeSlice.captured
#print axioms JsProof.Test262.IteratorResizeSlice.slots
#print axioms JsProof.Test262.IteratorResizeSlice.compared
#print axioms JsProof.Test262.IteratorResizeSlice.executed
#print axioms JsProof.Test262.IteratorResizeSlice.index
#print axioms JsProof.Test262.IteratorResizeSlice.stepped
#print axioms JsProof.Test262.IteratorResizeSlice.steps
#print axioms JsProof.Test262.IteratorResizeSlice.complete
#print axioms JsProof.Test262.IteratorResizeSlice.sound
#print axioms JsProof.Test262.IteratorResizeSlice.passBoth
#print axioms JsProof.Test262.IteratorResizeSlice.Staged.empty
#print axioms JsProof.Test262.IteratorResizeSlice.Staged.cons
#print axioms JsProof.Test262.IteratorResizeSlice.Staged.passBoth

def sample (s : String) :=
  match lexAll s with
  | .ok ts => (parse ts).any verify
  | _ => false

theorem lost : sample "for(let ctor of ctors){const rab=CreateResizableArrayBuffer(3*ctor.BYTES_PER_ELEMENT,8*ctor.BYTES_PER_ELEMENT);const fixedLength=new ctor(rab,0,3);const evil={valueOf:()=>{rab.resize(1*ctor.BYTES_PER_ELEMENT);return -1;}};assert.compareArray(ToNumbers(Array.prototype.slice.call(fixedLength,evil)),[undefined]);assert.sameValue(rab.byteLength,1*ctor.BYTES_PER_ELEMENT);}" = true := by kernel_rfl
#print axioms JsProof.Test262.IteratorResizeSlice.lost

theorem grown : sample "for(let ctor of ctors){const rab=CreateResizableArrayBuffer(2*ctor.BYTES_PER_ELEMENT,8*ctor.BYTES_PER_ELEMENT);const lengthTracking=new ctor(rab);for(let i=0;i<2;++i){lengthTracking[i]=MayNeedBigInt(lengthTracking,i+1);}const evil={valueOf:()=>{rab.resize(3*ctor.BYTES_PER_ELEMENT);return 3;}};assert.compareArray(ToNumbers(Array.prototype.slice.call(lengthTracking,1,evil)),[2]);assert.compareArray(ToNumbers(Array.prototype.slice.call(lengthTracking,1,evil)),[2,0]);assert.sameValue(rab.byteLength,3*ctor.BYTES_PER_ELEMENT);}" = true := by kernel_rfl
#print axioms JsProof.Test262.IteratorResizeSlice.grown

theorem wrongLength : sample "for(let ctor of ctors){const rab=CreateResizableArrayBuffer(3*ctor.BYTES_PER_ELEMENT,8*ctor.BYTES_PER_ELEMENT);const fixedLength=new ctor(rab,0,3);const evil={valueOf:()=>{rab.resize(1*ctor.BYTES_PER_ELEMENT);return -1;}};assert.compareArray(ToNumbers(Array.prototype.slice.call(fixedLength,evil)),[]);assert.sameValue(rab.byteLength,1*ctor.BYTES_PER_ELEMENT);}" = false := by kernel_rfl
#print axioms JsProof.Test262.IteratorResizeSlice.wrongLength

theorem stale : sample "for(let ctor of ctors){const rab=CreateResizableArrayBuffer(2*ctor.BYTES_PER_ELEMENT,8*ctor.BYTES_PER_ELEMENT);const lengthTracking=new ctor(rab);for(let i=0;i<2;++i){lengthTracking[i]=MayNeedBigInt(lengthTracking,i+1);}const evil={valueOf:()=>{rab.resize(3*ctor.BYTES_PER_ELEMENT);return 3;}};assert.compareArray(ToNumbers(Array.prototype.slice.call(lengthTracking,1,evil)),[2]);assert.compareArray(ToNumbers(Array.prototype.slice.call(lengthTracking,1,evil)),[2]);assert.sameValue(rab.byteLength,3*ctor.BYTES_PER_ELEMENT);}" = false := by kernel_rfl
#print axioms JsProof.Test262.IteratorResizeSlice.stale

theorem unwritten : sample "for(let ctor of ctors){const rab=CreateResizableArrayBuffer(2*ctor.BYTES_PER_ELEMENT,8*ctor.BYTES_PER_ELEMENT);const lengthTracking=new ctor(rab);for(let i=0;i<2;++i){lengthTracking[i]=MayNeedBigInt(lengthTracking,i+1);}const evil={valueOf:()=>{rab.resize(3*ctor.BYTES_PER_ELEMENT);return 3;}};assert.compareArray(ToNumbers(Array.prototype.slice.call(lengthTracking,1,evil)),[2]);assert.compareArray(ToNumbers(Array.prototype.slice.call(lengthTracking,1,evil)),[2,1]);assert.sameValue(rab.byteLength,3*ctor.BYTES_PER_ELEMENT);}" = false := by kernel_rfl
#print axioms JsProof.Test262.IteratorResizeSlice.unwritten

theorem mismatchedBytes : sample "for(let ctor of ctors){const rab=CreateResizableArrayBuffer(3*ctor.BYTES_PER_ELEMENT,8*ctor.BYTES_PER_ELEMENT);const fixedLength=new ctor(rab,0,3);const evil={valueOf:()=>{rab.resize(1*ctor.BYTES_PER_ELEMENT);return -1;}};assert.compareArray(ToNumbers(Array.prototype.slice.call(fixedLength,evil)),[undefined]);assert.sameValue(rab.byteLength,2*ctor.BYTES_PER_ELEMENT);}" = false := by kernel_rfl
#print axioms JsProof.Test262.IteratorResizeSlice.mismatchedBytes

theorem returnLine : sample "for(let ctor of ctors){const rab=CreateResizableArrayBuffer(3*ctor.BYTES_PER_ELEMENT,8*ctor.BYTES_PER_ELEMENT);const fixedLength=new ctor(rab,0,3);const evil={valueOf:()=>{rab.resize(1*ctor.BYTES_PER_ELEMENT);return\n-1;}};assert.compareArray(ToNumbers(Array.prototype.slice.call(fixedLength,evil)),[undefined]);assert.sameValue(rab.byteLength,1*ctor.BYTES_PER_ELEMENT);}" = false := by kernel_rfl
#print axioms JsProof.Test262.IteratorResizeSlice.returnLine

theorem overflow : sample "for(let ctor of ctors){const rab=CreateResizableArrayBuffer(3*ctor.BYTES_PER_ELEMENT,8*ctor.BYTES_PER_ELEMENT);const fixedLength=new ctor(rab,0,3);const evil={valueOf:()=>{rab.resize(9*ctor.BYTES_PER_ELEMENT);return -1;}};assert.compareArray(ToNumbers(Array.prototype.slice.call(fixedLength,evil)),[undefined]);assert.sameValue(rab.byteLength,1*ctor.BYTES_PER_ELEMENT);}" = false := by kernel_rfl
#print axioms JsProof.Test262.IteratorResizeSlice.overflow

theorem missingEffect : sample "for(let ctor of ctors){const rab=CreateResizableArrayBuffer(3*ctor.BYTES_PER_ELEMENT,8*ctor.BYTES_PER_ELEMENT);const fixedLength=new ctor(rab,0,3);const evil={valueOf:()=>{rab.resize(1*ctor.BYTES_PER_ELEMENT);return -1;}};assert.compareArray(ToNumbers(Array.prototype.slice.call(fixedLength,0)),[undefined]);assert.sameValue(rab.byteLength,1*ctor.BYTES_PER_ELEMENT);}" = false := by kernel_rfl
#print axioms JsProof.Test262.IteratorResizeSlice.missingEffect
end JsProof.Test262.IteratorResizeSlice
