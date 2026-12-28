import Test262TypedRABCallback
import Test262Reflexivity

/-!
Direct typed callbacks, short fixed views and reverse-order observations.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABCallback
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open TypedArrays (Element Witness)
open DataViews (Bytes zeros)
open Resizable (Block)
open TypedArrayResize (format)
open IteratorResize (Buffer Image Fill written extent Region Site Change owner)
open ArrayCallback (Method Invocation Trail)
open KeyedTable.Read (take text word datum Reader Atom)
open IteratorResize.Read (nat width site)
open IteratorResizeCallback (Case Handler Reply Expected)

set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.TypedRABCallback.lexAll
#print axioms JsProof.Test262.TypedRABCallback.parse
#print axioms JsProof.Test262.TypedRABCallback.verify
#print axioms JsProof.Test262.TypedRABCallback.emitted
#print axioms JsProof.Test262.TypedRABCallback.start
#print axioms JsProof.Test262.TypedRABCallback.at_phase
#print axioms JsProof.Test262.TypedRABCallback.invoke_source
#print axioms JsProof.Test262.TypedRABCallback.during
#print axioms JsProof.Test262.TypedRABCallback.visited
#print axioms JsProof.Test262.TypedRABCallback.same_shape
#print axioms JsProof.Test262.TypedRABCallback.choose
#print axioms JsProof.Test262.TypedRABCallback.creates
#print axioms JsProof.Test262.TypedRABCallback.codec
#print axioms JsProof.Test262.TypedRABCallback.exact_output
#print axioms JsProof.Test262.TypedRABCallback.stored
#print axioms JsProof.Test262.TypedRABCallback.validates
#print axioms JsProof.Test262.TypedRABCallback.assertion_iff
#print axioms JsProof.Test262.TypedRABCallback.unique
#print axioms JsProof.Test262.TypedRABCallback.evaluate_iff
#print axioms JsProof.Test262.TypedRABCallback.execute
#print axioms JsProof.Test262.TypedRABCallback.case_iff
#print axioms JsProof.Test262.TypedRABCallback.loops
#print axioms JsProof.Test262.TypedRABCallback.check_iff
#print axioms JsProof.Test262.TypedRABCallback.passBoth

def sample (s : String) :=
  match lexAll s with
  | .ok ts => (parse ts).any verify
  | _ => false

theorem typedMapper : sample "let values;let rab;let resizeAfter;let resizeTo;function ShrinkMidIteration(n,ix,ta){CollectValuesAndResize(n,values,rab,resizeAfter,resizeTo);if(ta instanceof BigInt64Array || ta instanceof BigUint64Array){return 0n;}return 0;} for(let ctor of ctors){rab=CreateRabForTest(ctor);const lengthTracking=new ctor(rab,0);values=[];resizeAfter=1;resizeTo=1*ctor.BYTES_PER_ELEMENT;lengthTracking.map(ShrinkMidIteration);assert.compareArray(values,[0,undefined,undefined,undefined]);}" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedRABCallback.typedMapper

theorem copiedOnGrowth : sample "let values;let rab;let resizeAfter;let resizeTo;function ResizeMidIteration(n){CollectValuesAndResize(n,values,rab,resizeAfter,resizeTo);return n;} for(let ctor of ctors){rab=CreateRabForTest(ctor);const lengthTracking=new ctor(rab,0);values=[];resizeAfter=1;resizeTo=7*ctor.BYTES_PER_ELEMENT;lengthTracking.map(ResizeMidIteration);assert.compareArray(values,[0,2,4,6]);}" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedRABCallback.copiedOnGrowth

theorem emptyFilter : sample "let values;let rab;let resizeAfter;let resizeTo;function ResizeMidIteration(n){CollectValuesAndResize(n,values,rab,resizeAfter,resizeTo);return false;} for(let ctor of ctors){rab=CreateRabForTest(ctor);const lengthTracking=new ctor(rab,0);values=[];resizeAfter=1;resizeTo=1*ctor.BYTES_PER_ELEMENT;assert.compareArray(ToNumbers(lengthTracking.filter(ResizeMidIteration)),[]);assert.compareArray(values,[0,undefined,undefined,undefined]);}" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedRABCallback.emptyFilter

theorem reverse : sample "let values;let rab;let resizeAfter;let resizeTo;function ResizeMidIteration(acc,n){return CollectValuesAndResize(n,values,rab,resizeAfter,resizeTo);} for(let ctor of ctors){rab=CreateRabForTest(ctor);const lengthTracking=new ctor(rab,0);values=[];resizeAfter=1;resizeTo=2*ctor.BYTES_PER_ELEMENT;lengthTracking.reduceRight(ResizeMidIteration,'ok');assert.compareArray(values,[6,undefined,2,0]);}" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedRABCallback.reverse

theorem fixed : sample "let values;let rab;let resizeAfter;let resizeTo;function ResizeMidIteration(n){return CollectValuesAndResize(n,values,rab,resizeAfter,resizeTo);} for(let ctor of ctors){rab=CreateRabForTest(ctor);const lengthTracking=new ctor(rab,0,3);values=[];resizeAfter=1;resizeTo=1*ctor.BYTES_PER_ELEMENT;assert(lengthTracking.every(ResizeMidIteration));assert.compareArray(values,[0,undefined,undefined]);}" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedRABCallback.fixed

theorem withOffset : sample "let values;let rab;let resizeAfter;let resizeTo;function ResizeMidIteration(n){CollectValuesAndResize(n,values,rab,resizeAfter,resizeTo);return false;} for(let ctor of ctors){rab=CreateRabForTest(ctor);const lengthTracking=new ctor(rab,1*ctor.BYTES_PER_ELEMENT);values=[];resizeAfter=1;resizeTo=1*ctor.BYTES_PER_ELEMENT;assert.sameValue(lengthTracking.findLastIndex(ResizeMidIteration),-1);assert.compareArray(values,[6,undefined,undefined]);}" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedRABCallback.withOffset

theorem badPosition : sample "let values;let rab;let resizeAfter;let resizeTo;function ShrinkMidIteration(n,ix,ta){CollectValuesAndResize(n,values,rab,resizeAfter,resizeTo);if(ta instanceof BigInt64Array || ta instanceof BigUint64Array){return 0n;}return 0;} for(let ctor of ctors){rab=CreateRabForTest(ctor);const lengthTracking=new ctor(rab,0);values=[];resizeAfter=1;resizeTo=1*ctor.BYTES_PER_ELEMENT;lengthTracking.map(ShrinkMidIteration);assert.compareArray(values,[0,2,undefined,undefined]);}" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedRABCallback.badPosition

theorem badBigInt : sample "let values;let rab;let resizeAfter;let resizeTo;function ResizeMidIteration(n){CollectValuesAndResize(n,values,rab,resizeAfter,resizeTo);return n;} for(let ctor of ctors){rab=CreateRabForTest(ctor);const lengthTracking=new ctor(rab,0);values=[];resizeAfter=1;resizeTo=1*ctor.BYTES_PER_ELEMENT;lengthTracking.map(ResizeMidIteration);assert.compareArray(values,[0,undefined,undefined,undefined]);}" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedRABCallback.badBigInt

theorem wrongHolder : sample "let values;let rab;let resizeAfter;let resizeTo;function ShrinkMidIteration(n,ix,ta){CollectValuesAndResize(n,values,rab,resizeAfter,resizeTo);if(ta instanceof BigInt64Array || ta instanceof BigUint64Array){return 0n;}return 0;} for(let ctor of ctors){rab=CreateRabForTest(ctor);const lengthTracking=new ctor(rab,0);values=[];resizeAfter=1;resizeTo=1*ctor.BYTES_PER_ELEMENT;fixedLength.map(ShrinkMidIteration);assert.compareArray(values,[0,undefined,undefined,undefined]);}" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedRABCallback.wrongHolder

theorem missedResize : sample "let values;let rab;let resizeAfter;let resizeTo;function ResizeMidIteration(n){return CollectValuesAndResize(n,values,rab,resizeAfter,resizeTo);} for(let ctor of ctors){rab=CreateRabForTest(ctor);const lengthTracking=new ctor(rab,0);values=[];resizeAfter=6;resizeTo=2*ctor.BYTES_PER_ELEMENT;lengthTracking.forEach(ResizeMidIteration);assert.compareArray(values,[0,2,4,6]);}" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedRABCallback.missedResize

theorem selfWrite : sample "let values;let rab;let resizeAfter;let resizeTo;function ResizeMidIteration(n){CollectValuesAndResize(n,values,rab,resizeAfter,resizeTo);return false;} for(let ctor of ctors){rab=CreateRabForTest(ctor);const lengthTracking=new ctor(rab,0);values=[];rab=rab;resizeAfter=1;resizeTo=7*ctor.BYTES_PER_ELEMENT;assert(!lengthTracking.some(ResizeMidIteration));assert.compareArray(values,[0,2,4,6]);}" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedRABCallback.selfWrite

theorem changedBuffer : sample "let values;let rab;let resizeAfter;let resizeTo;function ResizeMidIteration(n){CollectValuesAndResize(n,values,rab,resizeAfter,resizeTo);return false;} for(let ctor of ctors){rab=CreateRabForTest(ctor);const lengthTracking=new ctor(rab,0);values=[];rab=values;resizeAfter=1;resizeTo=7*ctor.BYTES_PER_ELEMENT;assert(!lengthTracking.some(ResizeMidIteration));assert.compareArray(values,[0,2,4,6]);}" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedRABCallback.changedBuffer
end JsProof.Test262.TypedRABCallback
