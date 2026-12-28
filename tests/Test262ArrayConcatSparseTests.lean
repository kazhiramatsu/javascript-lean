import Test262ArrayConcatSparse
import Test262Reflexivity

/-!
Synthetic gap, boundary and element controls.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayConcatSparse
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
open IteratorCells.Id (objectCtor)
open Assignments (ascii)
open ArrayEdge.Read (throwing)
open IteratorMutate (setValue assigned)
open ArrayConcatItems (spread spreadKey symbolCtor methodKey Reads defineId)
open ArrayConcat.Sparse (free)

set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096

#print axioms JsProof.Objects.ArrayConcat.Sparse.limit
#print axioms JsProof.Objects.ArrayConcat.Sparse.missing
#print axioms JsProof.Objects.ArrayConcat.Sparse.undefined
#print axioms JsProof.Objects.ArrayConcat.Sparse.probe
#print axioms JsProof.Objects.ArrayConcat.Sparse.copies
#print axioms JsProof.Objects.ArrayConcat.Sparse.loop_bound
#print axioms JsProof.Objects.ArrayConcat.Sparse.reserved
#print axioms JsProof.Objects.ArrayConcat.Sparse.spread
#print axioms JsProof.Test262.ArrayConcatSparse.lexAll
#print axioms JsProof.Test262.ArrayConcatSparse.parse
#print axioms JsProof.Test262.ArrayConcatSparse.verify
#print axioms JsProof.Test262.ArrayConcatSparse.ordinary
#print axioms JsProof.Test262.ArrayConcatSparse.measured
#print axioms JsProof.Test262.ArrayConcatSparse.segments
#print axioms JsProof.Test262.ArrayConcatSparse.called
#print axioms JsProof.Test262.ArrayConcatSparse.compared
#print axioms JsProof.Test262.ArrayConcatSparse.first
#print axioms JsProof.Test262.ArrayConcatSparse.last
#print axioms JsProof.Test262.ArrayConcatSparse.updated
#print axioms JsProof.Test262.ArrayConcatSparse.completed
#print axioms JsProof.Test262.ArrayConcatSparse.sound
#print axioms JsProof.Test262.ArrayConcatSparse.passBoth

def sample (s : String) :=
  match lexAll s with
  | .ok ts => (parse ts).any verify
  | _ => false

theorem inherited :
    let parent := IteratorCells.arrayPrototype.put (indexKey 2048) (.data (num 3) true false true)
    let h := (IteratorCells.direct (.array [])).setNode arrayProto parent
    free h source 2048 = true ∧ free h source 2049 = false := by
  exact ⟨rfl,rfl⟩

#print axioms JsProof.Test262.ArrayConcatSparse.inherited

theorem upperEdge : sample "var obj={length:2};obj[Symbol.isConcatSpreadable]=true;assert.compareArray([void 0,void 0],[].concat(obj));obj.length=4294967295;assert.compareArray(new Array(4294967295),[].concat(obj));" = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayConcatSparse.upperEdge

theorem zeroLength : sample "var obj={length:2};obj[Symbol.isConcatSpreadable]=true;assert.compareArray([void 0,void 0],[].concat(obj));obj.length=0;assert.compareArray(new Array(0),[].concat(obj));" = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayConcatSparse.zeroLength

theorem nonempty : sample "var obj={length:2};obj[Symbol.isConcatSpreadable]=true;assert.compareArray([true,void 0],[].concat(obj));obj.length=4294967295;assert.compareArray(new Array(4294967295),[].concat(obj));" = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayConcatSparse.nonempty

theorem wrongSize : sample "var obj={length:2};obj[Symbol.isConcatSpreadable]=true;assert.compareArray([void 0,void 0],[].concat(obj));obj.length=81;assert.compareArray(new Array(4294967295),[].concat(obj));" = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayConcatSparse.wrongSize

theorem overflow : sample "var obj={length:2};obj[Symbol.isConcatSpreadable]=true;assert.compareArray([void 0,void 0],[].concat(obj));obj.length=4294967296;assert.compareArray(new Array(4294967296),[].concat(obj));" = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayConcatSparse.overflow

theorem falseFlag : sample "var obj={length:2};obj[Symbol.isConcatSpreadable]=false;assert.compareArray([void 0,void 0],[].concat(obj));obj.length=4294967295;assert.compareArray(new Array(4294967295),[].concat(obj));" = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayConcatSparse.falseFlag

theorem receiverProperty : sample "var obj={1:false,length:2};obj[Symbol.isConcatSpreadable]=true;assert.compareArray([void 0,void 0],[].concat(obj));obj.length=4294967295;assert.compareArray(new Array(4294967295),[].concat(obj));" = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayConcatSparse.receiverProperty
end JsProof.Test262.ArrayConcatSparse
