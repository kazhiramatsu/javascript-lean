import Test262ArrayConcatCreate
import Test262Reflexivity

/-!
Synthetic receiver, inherited descriptor, helper and prototype controls.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayConcatCreate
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
open IteratorCells.Id (numberProto)

set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096

#print axioms JsProof.Objects.Arrays.OwnOnly.create_first
#print axioms JsProof.Objects.Arrays.OwnOnly.contrast
#print axioms JsProof.Objects.Arrays.OwnOnly.write
#print axioms JsProof.Objects.Arrays.OwnOnly.writes
#print axioms JsProof.Test262.ArrayConcatCreate.lexAll
#print axioms JsProof.Test262.ArrayConcatCreate.parse
#print axioms JsProof.Test262.ArrayConcatCreate.verify
#print axioms JsProof.Test262.ArrayConcatCreate.resolved_ok
#print axioms JsProof.Test262.ArrayConcatCreate.builtin
#print axioms JsProof.Test262.ArrayConcatCreate.locked_ok
#print axioms JsProof.Test262.ArrayConcatCreate.installed
#print axioms JsProof.Test262.ArrayConcatCreate.invoked
#print axioms JsProof.Test262.ArrayConcatCreate.boxed
#print axioms JsProof.Test262.ArrayConcatCreate.chosen
#print axioms JsProof.Test262.ArrayConcatCreate.probed
#print axioms JsProof.Test262.ArrayConcatCreate.completed
#print axioms JsProof.Test262.ArrayConcatCreate.sound
#print axioms JsProof.Test262.ArrayConcatCreate.passBoth

def sample (helper : Bool) (s : String) :=
  match lexAll s with
  | .ok ts => (parse ts).any (verify helper)
  | _ => false

theorem array : sample true "Object.defineProperty(Array.prototype,\"0\",{value:21,writable:false,configurable:true});var oldArr=[9];var newArr=Array.prototype.concat.call(oldArr);verifyProperty(newArr,\"0\",{value:9,writable:true,enumerable:true,configurable:true});" = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayConcatCreate.array

theorem objectNumber : sample true "Object.defineProperty(Array.prototype,\"0\",{value:21,writable:false,configurable:true});var newArrayFromConcat=Array.prototype.concat.call(2);assert(newArrayFromConcat[0] instanceof Number);verifyProperty(newArrayFromConcat,\"0\",{writable:true,enumerable:true,configurable:true});" = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayConcatCreate.objectNumber

theorem absent : sample false "assert.sameValue(Array.prototype.concat.prototype,void 0);" = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayConcatCreate.absent

theorem helperAbsent : sample false "Object.defineProperty(Array.prototype,\"0\",{value:21,writable:false,configurable:true});var oldArr=[9];var newArr=Array.prototype.concat.call(oldArr);verifyProperty(newArr,\"0\",{value:9,writable:true,enumerable:true,configurable:true});" = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayConcatCreate.helperAbsent

theorem helperExtra : sample true "assert.sameValue(Array.prototype.concat.prototype,void 0);" = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayConcatCreate.helperExtra

theorem wrongValue : sample true "Object.defineProperty(Array.prototype,\"0\",{value:21,writable:false,configurable:true});var oldArr=[9];var newArr=Array.prototype.concat.call(oldArr);verifyProperty(newArr,\"0\",{value:21,writable:true,enumerable:true,configurable:true});" = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayConcatCreate.wrongValue

theorem wrongAttributes : sample true "Object.defineProperty(Array.prototype,\"0\",{value:21,writable:false,configurable:true});var oldArr=[9];var newArr=Array.prototype.concat.call(oldArr);verifyProperty(newArr,\"0\",{value:9,writable:true,enumerable:false,configurable:true});" = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayConcatCreate.wrongAttributes

theorem missingBrand : sample true "Object.defineProperty(Array.prototype,\"0\",{value:21,writable:false,configurable:true});var newArrayFromConcat=Array.prototype.concat.call(2);verifyProperty(newArrayFromConcat,\"0\",{writable:true,enumerable:true,configurable:true});" = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayConcatCreate.missingBrand

theorem wrongBrand : sample true "Object.defineProperty(Array.prototype,\"0\",{value:21,writable:false,configurable:true});var newArrayFromConcat=Array.prototype.concat.call(2);assert(newArrayFromConcat[0] instanceof Object);verifyProperty(newArrayFromConcat,\"0\",{writable:true,enumerable:true,configurable:true});" = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayConcatCreate.wrongBrand

theorem stale : sample true "Object.defineProperty(Array.prototype,\"0\",{value:21,writable:false,configurable:true});var newArrayFromConcat=Array.prototype.concat.call(2);assert(newArrayFromConcat[0] instanceof Number);verifyProperty(newArrayFromConcat,\"0\",{writable:true,enumerable:true,configurable:true});;" = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayConcatCreate.stale

theorem prototypeWrite : sample true "Object.defineProperty(Array.prototype,\"0\",{value:21,writable:true,configurable:true});var oldArr=[9];var newArr=Array.prototype.concat.call(oldArr);verifyProperty(newArr,\"0\",{value:9,writable:true,enumerable:true,configurable:true});" = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayConcatCreate.prototypeWrite
end JsProof.Test262.ArrayConcatCreate
