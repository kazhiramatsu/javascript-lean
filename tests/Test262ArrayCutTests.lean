import Test262ArrayCut
import Test262Reflexivity

/-!
Independent allocation and accessor controls.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayCut
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text number Reader)
open IteratorCells (State Memory plain literal Elements)
open IteratorCells.Read (binding value array)
open IteratorCells.Id (root source control expected repeated arrayCtor arrayProto global)
open Assign (lengthKey indexKey)
open ArrayThis.Read (returned bool endLine)
open ArrayPrepare.Read (small raises endRaises)
open Iteration
open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (same)
open ArrayThis (checkedField checked_get methodId variableSlot)
open ArrayPrepare (functionProto callId rangeProto freshError exception)
open ArrayEdge (pushId push)
open IteratorMutate (setValue assigned)
open Assignments (ascii)

open ArrayCopy (boolProto)
open ArrayAt.Read (series)
open IteratorCells.Id (numberProto stringProto)

open ArrayEdge.Read (throwing)
open IteratorMutate (increment increased)

set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.ArrayCut.lexAll
#print axioms JsProof.Test262.ArrayCut.parse
#print axioms JsProof.Test262.ArrayCut.verify
#print axioms JsProof.Test262.ArrayCut.writes
#print axioms JsProof.Test262.ArrayCut.allocation
#print axioms JsProof.Test262.ArrayCut.capacity
#print axioms JsProof.Test262.ArrayCut.small_result
#print axioms JsProof.Test262.ArrayCut.natural
#print axioms JsProof.Test262.ArrayCut.measure
#print axioms JsProof.Test262.ArrayCut.built
#print axioms JsProof.Test262.ArrayCut.rejected
#print axioms JsProof.Test262.ArrayCut.no_elements
#print axioms JsProof.Test262.ArrayCut.fresh_range
#print axioms JsProof.Test262.ArrayCut.increased_by_one
#print axioms JsProof.Test262.ArrayCut.stored
#print axioms JsProof.Test262.ArrayCut.getter
#print axioms JsProof.Test262.ArrayCut.setter
#print axioms JsProof.Test262.ArrayCut.empty_script
#print axioms JsProof.Test262.ArrayCut.insert_script
#print axioms JsProof.Test262.ArrayCut.inserted
#print axioms JsProof.Test262.ArrayCut.obtained
#print axioms JsProof.Test262.ArrayCut.saved
#print axioms JsProof.Test262.ArrayCut.no_args
#print axioms JsProof.Test262.ArrayCut.getter_size
#print axioms JsProof.Test262.ArrayCut.ordinary
#print axioms JsProof.Test262.ArrayCut.done
#print axioms JsProof.Test262.ArrayCut.sound
#print axioms JsProof.Test262.ArrayCut.passBoth

def sample (s : String) :=
  match lexAll s with
  | .ok ts => (parse ts).any verify
  | _ => false

theorem huge : sample "assert.throws(RangeError,()=>{var obj={};obj.slice=Array.prototype.slice;obj[1]=4;obj[4294967301]='z';obj.length=4294967302;obj.slice(3,4294967301);});" = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayCut.huge

theorem just_inside : sample "assert.throws(RangeError,()=>{var obj={};obj.slice=Array.prototype.slice;obj[1]=4;obj[4294967301]='z';obj.length=4294967302;obj.slice(6,4294967301);});" = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayCut.just_inside

theorem failing_insert : sample "var a={get length(){return 0;},splice:Array.prototype.splice};try{a.splice(7,0,\"p\");throw new Test262Error(\"accepted\");}catch(e){if(!(e instanceof TypeError)){throw e;}}" = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayCut.failing_insert

theorem return_line : sample "var a={get length(){return\n0;},splice:Array.prototype.splice};try{a.splice(7,0,\"p\");throw new Test262Error(\"accepted\");}catch(e){if(!(e instanceof TypeError)){throw e;}}" = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayCut.return_line

theorem accessors : sample "var getCallCount=3,setCallCount=4;var lengthValue;var obj={get length(){getCallCount+=1;return \"12\";},set length(v){setCallCount+=1;lengthValue=v;}};Array.prototype.splice.call(obj);assert.sameValue(getCallCount,4);assert.sameValue(setCallCount,5);assert.sameValue(lengthValue,12);" = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayCut.accessors

theorem stale_setter : sample "var getCallCount=3,setCallCount=4;var lengthValue;var obj={get length(){getCallCount+=1;return \"12\";},set length(v){setCallCount+=1;lengthValue=v;}};Array.prototype.splice.call(obj);assert.sameValue(getCallCount,4);assert.sameValue(setCallCount,5);assert.sameValue(lengthValue,'12');" = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayCut.stale_setter

theorem stale_count : sample "var getCallCount=3,setCallCount=4;var lengthValue;var obj={get length(){getCallCount+=1;return \"12\";},set length(v){setCallCount+=1;lengthValue=v;}};Array.prototype.splice.call(obj);assert.sameValue(getCallCount,3);assert.sameValue(setCallCount,5);assert.sameValue(lengthValue,12);" = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayCut.stale_count

#print axioms JsProof.Objects.ArrayEdit.Slice.size
#print axioms JsProof.Objects.ArrayEdit.Slice.allocation_throws

#print axioms JsProof.Objects.ArrayEdit.Slice.overflowing

#print axioms JsProof.Objects.ArrayEdit.Slice.no_copy
end JsProof.Test262.ArrayCut
