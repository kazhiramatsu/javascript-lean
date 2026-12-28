import Test262TypedRABIterator
import Test262Reflexivity

/-!
Direct typed iterators and invalidation between next calls.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABIterator
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open TypedArrays (Element Witness)
open DataViews (Bytes zeros)
open Resizable (Block)
open KeyedTable.Read (take word Reader)
open IteratorResize (Case Trace Final Fill Image written extent iterator heap owner method run)

set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.TypedRABIterator.lexAll
#print axioms JsProof.Test262.TypedRABIterator.parse
#print axioms JsProof.Test262.TypedRABIterator.verify
#print axioms JsProof.Test262.TypedRABIterator.lookup
#print axioms JsProof.Test262.TypedRABIterator.valid
#print axioms JsProof.Test262.TypedRABIterator.invalid
#print axioms JsProof.Test262.TypedRABIterator.started
#print axioms JsProof.Test262.TypedRABIterator.case_iff
#print axioms JsProof.Test262.TypedRABIterator.Checked.unique
#print axioms JsProof.Test262.TypedRABIterator.loops
#print axioms JsProof.Test262.TypedRABIterator.check_iff
#print axioms JsProof.Test262.TypedRABIterator.passBoth

def sample (s : String) :=
  match lexAll s with
  | .ok ts => (parse ts).any verify
  | _ => false

theorem entryRead : sample "for(let ctor of ctors){const rab=CreateRabForTest(ctor);const lengthTracking=new ctor(rab,0);TestIterationAndResize(lengthTracking.entries(),[[0,0],[1,2]],rab,1,2*ctor.BYTES_PER_ELEMENT);}" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedRABIterator.entryRead

theorem shortened : sample "for(let ctor of ctors){const rab=CreateRabForTest(ctor);const lengthTracking=new ctor(rab,0,2);assert.throws(TypeError,()=>{TestIterationAndResize(lengthTracking.keys(),null,rab,1,1*ctor.BYTES_PER_ELEMENT);});}" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedRABIterator.shortened

theorem dynamic : sample "for(let ctor of ctors){const rab=CreateRabForTest(ctor);const lengthTracking=new ctor(rab,1*ctor.BYTES_PER_ELEMENT);TestIterationAndResize(lengthTracking.values(),[2,4,6,0,0],rab,1,6*ctor.BYTES_PER_ELEMENT);}" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedRABIterator.dynamic

theorem wrongGrowth : sample "for(let ctor of ctors){const rab=CreateRabForTest(ctor);const lengthTracking=new ctor(rab,1*ctor.BYTES_PER_ELEMENT);TestIterationAndResize(lengthTracking.values(),[2,4,6],rab,1,6*ctor.BYTES_PER_ELEMENT);}" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedRABIterator.wrongGrowth

theorem wrongThrows : sample "for(let ctor of ctors){const rab=CreateRabForTest(ctor);const lengthTracking=new ctor(rab,0);assert.throws(TypeError,()=>{TestIterationAndResize(lengthTracking.keys(),null,rab,1,1*ctor.BYTES_PER_ELEMENT);});}" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedRABIterator.wrongThrows

theorem wrongName : sample "for(let ctor of ctors){const rab=CreateRabForTest(ctor);const lengthTracking=new ctor(rab,0);TestIterationAndResize(fixedLength.entries(),[[0,0],[1,2]],rab,1,2*ctor.BYTES_PER_ELEMENT);}" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedRABIterator.wrongName

theorem wrongMethod : sample "for(let ctor of ctors){const rab=CreateRabForTest(ctor);const lengthTracking=new ctor(rab,0);TestIterationAndResize(lengthTracking.values(),[[0,0],[1,2]],rab,1,2*ctor.BYTES_PER_ELEMENT);}" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedRABIterator.wrongMethod

theorem badStart : sample "for(let ctor of ctors){const rab=CreateRabForTest(ctor);const lengthTracking=new ctor(rab,0,6);assert.throws(TypeError,()=>{TestIterationAndResize(lengthTracking.keys(),null,rab,1,1*ctor.BYTES_PER_ELEMENT);});}" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedRABIterator.badStart

theorem badKind : sample "for(let ctor of ctors){const rab=CreateRabForTest(ctor);const lengthTracking=new ctor(rab,0,2);assert.throws(TypeError,()=>{TestIterationAndResize(lengthTracking.keys(1),null,rab,1,1*ctor.BYTES_PER_ELEMENT);});}" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedRABIterator.badKind
end JsProof.Test262.TypedRABIterator
