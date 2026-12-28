import Test262IteratorSearch
import Test262Reflexivity

/-!
Independent views and phase-change controls.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorSearch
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
open ArraySearch (Method Request Query Searches Visits Trail)
open KeyedTable.Read (take text word datum Reader Atom number)
open IteratorResize.Read (nat name width)
open Assign (lengthKey indexKey)
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.IteratorSearch.lexAll
#print axioms JsProof.Test262.IteratorSearch.parse
#print axioms JsProof.Test262.IteratorSearch.verify
#print axioms JsProof.Test262.IteratorSearch.installed
#print axioms JsProof.Test262.IteratorSearch.reads
#print axioms JsProof.Test262.IteratorSearch.valueOf
#print axioms JsProof.Test262.IteratorSearch.change
#print axioms JsProof.Test262.IteratorSearch.numeric
#print axioms JsProof.Test262.IteratorSearch.phases
#print axioms JsProof.Test262.IteratorSearch.ready_iff
#print axioms JsProof.Test262.IteratorSearch.size_preserved
#print axioms JsProof.Test262.IteratorSearch.Case.size_preserved
#print axioms JsProof.Test262.IteratorSearch.Case.length
#print axioms JsProof.Test262.IteratorSearch.measured
#print axioms JsProof.Test262.IteratorSearch.prepared
#print axioms JsProof.Test262.IteratorSearch.captured
#print axioms JsProof.Test262.IteratorSearch.growth_keeps_bound
#print axioms JsProof.Test262.IteratorSearch.reads_cell
#print axioms JsProof.Test262.IteratorSearch.exact_probe
#print axioms JsProof.Test262.IteratorSearch.snapshot
#print axioms JsProof.Test262.IteratorSearch.invalid_key
#print axioms JsProof.Test262.IteratorSearch.invalid_can_match
#print axioms JsProof.Test262.IteratorSearch.Searched.hit
#print axioms JsProof.Test262.IteratorSearch.Searched.miss
#print axioms JsProof.Test262.IteratorSearch.tested
#print axioms JsProof.Test262.IteratorSearch.searched
#print axioms JsProof.Test262.IteratorSearch.complete
#print axioms JsProof.Test262.IteratorSearch.Physical.chain
#print axioms JsProof.Test262.IteratorSearch.Physical.extents
#print axioms JsProof.Test262.IteratorSearch.sound
#print axioms JsProof.Test262.IteratorSearch.passBoth
#print axioms JsProof.Test262.IteratorSearch.Staged.empty
#print axioms JsProof.Test262.IteratorSearch.Staged.cons
#print axioms JsProof.Test262.IteratorSearch.Staged.passBoth

def sample (s : String) :=
  match lexAll s with
  | .ok ts => (parse ts).any verify
  | _ => false

theorem oob : sample "for(let ctor of ctors){const rab=CreateResizableArrayBuffer(3*ctor.BYTES_PER_ELEMENT,8*ctor.BYTES_PER_ELEMENT);const fixedLength=new ctor(rab,0,3);let evil={valueOf:()=>{rab.resize(1*ctor.BYTES_PER_ELEMENT);return -1;}};assert(!Array.prototype.includes.call(fixedLength,undefined));assert(Array.prototype.includes.call(fixedLength,undefined,evil));}" = true := by kernel_rfl
#print axioms JsProof.Test262.IteratorSearch.oob

theorem tracking : sample "for(let ctor of ctors){const rab=CreateResizableArrayBuffer(5*ctor.BYTES_PER_ELEMENT,8*ctor.BYTES_PER_ELEMENT);const lengthTracking=new ctor(rab);for(let i=0;i<5;++i){lengthTracking[i]=MayNeedBigInt(lengthTracking,2*i);}let evil={valueOf:()=>{rab.resize(7*ctor.BYTES_PER_ELEMENT);return -1;}};let n=MayNeedBigInt(lengthTracking,8);assert.sameValue(Array.prototype.lastIndexOf.call(lengthTracking,n),4);assert.sameValue(Array.prototype.lastIndexOf.call(lengthTracking,n,evil),4);}" = true := by kernel_rfl
#print axioms JsProof.Test262.IteratorSearch.tracking

theorem index_hole : sample "for(let ctor of ctors){const rab=CreateResizableArrayBuffer(3*ctor.BYTES_PER_ELEMENT,8*ctor.BYTES_PER_ELEMENT);const fixedLength=new ctor(rab,0,3);let evil={valueOf:()=>{rab.resize(1*ctor.BYTES_PER_ELEMENT);return -1;}};assert.sameValue(Array.prototype.indexOf.call(fixedLength,MayNeedBigInt(fixedLength,0)),0);assert.sameValue(Array.prototype.indexOf.call(fixedLength,undefined,evil),-1);}" = true := by kernel_rfl
#print axioms JsProof.Test262.IteratorSearch.index_hole

theorem single : sample "for(let ctor of ctors){const rab=CreateResizableArrayBuffer(5*ctor.BYTES_PER_ELEMENT,8*ctor.BYTES_PER_ELEMENT);const lengthTracking=new ctor(rab);lengthTracking[0]=MayNeedBigInt(lengthTracking,8);let evil={valueOf:()=>{rab.resize(7*ctor.BYTES_PER_ELEMENT);return -5;}};let n=MayNeedBigInt(lengthTracking,8);assert.sameValue(Array.prototype.indexOf.call(lengthTracking,n,-5),0);assert.sameValue(Array.prototype.indexOf.call(lengthTracking,n,evil),0);}" = true := by kernel_rfl
#print axioms JsProof.Test262.IteratorSearch.single

theorem false_hit : sample "for(let ctor of ctors){const rab=CreateResizableArrayBuffer(3*ctor.BYTES_PER_ELEMENT,8*ctor.BYTES_PER_ELEMENT);const fixedLength=new ctor(rab,0,3);let evil={valueOf:()=>{rab.resize(1*ctor.BYTES_PER_ELEMENT);return -1;}};assert.sameValue(Array.prototype.indexOf.call(fixedLength,MayNeedBigInt(fixedLength,0)),0);assert.sameValue(Array.prototype.indexOf.call(fixedLength,undefined,evil),2);}" = false := by kernel_rfl
#print axioms JsProof.Test262.IteratorSearch.false_hit

theorem split_arrow : sample "for(let ctor of ctors){const rab=CreateResizableArrayBuffer(3*ctor.BYTES_PER_ELEMENT,8*ctor.BYTES_PER_ELEMENT);const fixedLength=new ctor(rab,0,3);let evil={valueOf:()\n=>{rab.resize(1*ctor.BYTES_PER_ELEMENT);return -1;}};assert(!Array.prototype.includes.call(fixedLength,undefined));assert(Array.prototype.includes.call(fixedLength,undefined,evil));}" = false := by kernel_rfl
#print axioms JsProof.Test262.IteratorSearch.split_arrow

theorem split_return : sample "for(let ctor of ctors){const rab=CreateResizableArrayBuffer(3*ctor.BYTES_PER_ELEMENT,8*ctor.BYTES_PER_ELEMENT);const fixedLength=new ctor(rab,0,3);let evil={valueOf:()=>{rab.resize(1*ctor.BYTES_PER_ELEMENT);return\n-1;}};assert(!Array.prototype.includes.call(fixedLength,undefined));assert(Array.prototype.includes.call(fixedLength,undefined,evil));}" = false := by kernel_rfl
#print axioms JsProof.Test262.IteratorSearch.split_return

theorem wrong_field : sample "for(let ctor of ctors){const rab=CreateResizableArrayBuffer(5*ctor.BYTES_PER_ELEMENT,8*ctor.BYTES_PER_ELEMENT);const lengthTracking=new ctor(rab);for(let i=0;i<5;++i){lengthTracking[i]=MayNeedBigInt(lengthTracking,2*i);}let evil={valueOf:()=>{rab.resize(7*ctor.BYTES_PER_ELEMENT);return -1;}};let n=MayNeedBigInt(lengthTracking,8);assert.sameValue(Array.prototype.lastIndexOf.call(lengthTracking,n),4);assert.sameValue(Array.prototype.lastIndexOf.call(fixedLength,n,evil),4);}" = false := by kernel_rfl
#print axioms JsProof.Test262.IteratorSearch.wrong_field

theorem invalid_size : sample "for(let ctor of ctors){const rab=CreateResizableArrayBuffer(3*ctor.BYTES_PER_ELEMENT,8*ctor.BYTES_PER_ELEMENT);const fixedLength=new ctor(rab,0,3);let evil={valueOf:()=>{rab.resize(9*ctor.BYTES_PER_ELEMENT);return -1;}};assert(!Array.prototype.includes.call(fixedLength,undefined));assert(Array.prototype.includes.call(fixedLength,undefined,evil));}" = false := by kernel_rfl
#print axioms JsProof.Test262.IteratorSearch.invalid_size

theorem wrong_type : sample "for(let ctor of floatCtors){const rab=CreateResizableArrayBuffer(3*ctor.BYTES_PER_ELEMENT,8*ctor.BYTES_PER_ELEMENT);const fixedLength=new ctor(rab,0,3);let evil={valueOf:()=>{rab.resize(1*ctor.BYTES_PER_ELEMENT);return -1;}};assert(!Array.prototype.includes.call(fixedLength,undefined));assert(Array.prototype.includes.call(fixedLength,undefined,evil));}" = false := by kernel_rfl
#print axioms JsProof.Test262.IteratorSearch.wrong_type

#print axioms JsProof.Objects.ArraySearch.Visits.unchanged
#print axioms JsProof.Objects.ArraySearch.Prefix.unchanged
#print axioms JsProof.Objects.ArraySearch.Visits.snapshot_hit
#print axioms JsProof.Objects.ArraySearch.Visits.snapshot_miss
end JsProof.Test262.IteratorSearch
