import Test262ArraySortShort
import Test262Reflexivity

/-!
Independent singleton, wrong observation, shape and ASI controls.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArraySortShort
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
open IteratorMutate (increment increased)
open ArrayBorrow (requireOK)

set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096

#print axioms JsProof.Objects.ArraySort.Draft.early
#print axioms JsProof.Objects.ArraySort.Draft.unchanged
#print axioms JsProof.Objects.ArraySort.Draft.invoke_iff
#print axioms JsProof.Objects.ArraySort.Draft.deterministic
#print axioms JsProof.Objects.ArraySort.Draft.after_length
#print axioms JsProof.Test262.ArraySortShort.lexAll
#print axioms JsProof.Test262.ArraySortShort.parse
#print axioms JsProof.Test262.ArraySortShort.verify
#print axioms JsProof.Test262.ArraySortShort.invocation
#print axioms JsProof.Test262.ArraySortShort.written
#print axioms JsProof.Test262.ArraySortShort.borrowed
#print axioms JsProof.Test262.ArraySortShort.observed
#print axioms JsProof.Test262.ArraySortShort.resumed
#print axioms JsProof.Test262.ArraySortShort.diagnostic
#print axioms JsProof.Test262.ArraySortShort.sound
#print axioms JsProof.Test262.ArraySortShort.passBoth

def sample (s : String) :=
  match lexAll s with
  | .ok ts => (parse ts).any verify
  | _ => false

theorem singleton : sample "var lengthReadCount=4; var accessCount=3; var obj={ get length(){lengthReadCount+=1;return 1;}, get 0(){accessCount+=1;return 7;}, set 0(value){accessCount+=1;} }; Array.prototype.sort.call(obj); assert.sameValue(lengthReadCount,5,'length'); assert.sameValue(accessCount,3,'index');" = true := by kernel_rfl
#print axioms JsProof.Test262.ArraySortShort.singleton

theorem wrongDraftIndex : sample "var lengthReadCount=4; var accessCount=3; var obj={ get length(){lengthReadCount+=1;return 1;}, get 0(){accessCount+=1;return 7;}, set 0(value){accessCount+=1;} }; Array.prototype.sort.call(obj); assert.sameValue(lengthReadCount,5,'length'); assert.sameValue(accessCount,5,'index');" = false := by kernel_rfl
#print axioms JsProof.Test262.ArraySortShort.wrongDraftIndex

theorem wrongLength : sample "var lengthReadCount=4; var accessCount=3; var obj={ get length(){lengthReadCount+=1;return 1;}, get 0(){accessCount+=1;return 7;}, set 0(value){accessCount+=1;} }; Array.prototype.sort.call(obj); assert.sameValue(lengthReadCount,4,'length'); assert.sameValue(accessCount,3,'index');" = false := by kernel_rfl
#print axioms JsProof.Test262.ArraySortShort.wrongLength

theorem notASingleton : sample "var lengthReadCount=4; var accessCount=3; var obj={ get length(){lengthReadCount+=1;return 2;}, get 0(){accessCount+=1;return 7;}, set 0(value){accessCount+=1;} }; Array.prototype.sort.call(obj); assert.sameValue(lengthReadCount,5,'length'); assert.sameValue(accessCount,3,'index');" = false := by kernel_rfl
#print axioms JsProof.Test262.ArraySortShort.notASingleton

theorem lineBreak : sample "var lengthReadCount=4; var accessCount=3; var obj={ get length(){lengthReadCount+=1;return 1;}, get 0(){accessCount+=1;return\n7;}, set 0(value){accessCount+=1;} }; Array.prototype.sort.call(obj); assert.sameValue(lengthReadCount,5,'length'); assert.sameValue(accessCount,3,'index');" = false := by kernel_rfl
#print axioms JsProof.Test262.ArraySortShort.lineBreak

theorem otherReceiver : sample "var lengthReadCount=4; var accessCount=3; var obj={ get length(){lengthReadCount+=1;return 1;}, get 0(){accessCount+=1;return 7;}, set 0(value){accessCount+=1;} }; Array.prototype.sort.call(Array); assert.sameValue(lengthReadCount,5,'length'); assert.sameValue(accessCount,3,'index');" = false := by kernel_rfl
#print axioms JsProof.Test262.ArraySortShort.otherReceiver

theorem otherSetter : sample "var lengthReadCount=4; var accessCount=3; var obj={ get length(){lengthReadCount+=1;return 1;}, get 0(){accessCount+=1;return 7;}, set 1(value){accessCount+=1;} }; Array.prototype.sort.call(obj); assert.sameValue(lengthReadCount,5,'length'); assert.sameValue(accessCount,3,'index');" = false := by kernel_rfl
#print axioms JsProof.Test262.ArraySortShort.otherSetter

theorem extra : sample "var lengthReadCount=4; var accessCount=3; var obj={ get length(){lengthReadCount+=1;return 1;}, get 0(){accessCount+=1;return 7;}, set 0(value){accessCount+=1;} }; Array.prototype.sort.call(obj); assert.sameValue(lengthReadCount,5,'length'); assert.sameValue(accessCount,3,'index');obj[0];" = false := by kernel_rfl
#print axioms JsProof.Test262.ArraySortShort.extra
end JsProof.Test262.ArraySortShort
