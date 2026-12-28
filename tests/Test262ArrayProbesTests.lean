import Test262ArrayProbes
import Test262Reflexivity

/-!
Synthetic blocked array shrinks with independent strict controls,
forward and reverse traversal, unvisited keys and early termination.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayProbes
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text datum Reader)
open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (same)
open IteratorCells (plain literal)
open IteratorCells.Read (binding value declaration)
open IteratorCells.Id (source control expected arrayProto)
open Assign (lengthKey indexKey)
open ArraySearch (Method Request Trail Searches)
open ArrayBarrier (Getters Phase Memory Snapshot install installed matching retained_snapshot
  Retained call base field Installed)
open ArrayHost (methodName methodRef)

set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.ArrayProbes.lexAll
#print axioms JsProof.Test262.ArrayProbes.parse
#print axioms JsProof.Test262.ArrayProbes.verify
#print axioms JsProof.Test262.ArrayProbes.descriptors
#print axioms JsProof.Test262.ArrayProbes.observed
#print axioms JsProof.Test262.ArrayProbes.abrupt
#print axioms JsProof.Test262.ArrayProbes.complete
#print axioms JsProof.Test262.ArrayProbes.successful_match
#print axioms JsProof.Test262.ArrayProbes.strict_trigger
#print axioms JsProof.Test262.ArrayProbes.partial_effect
#print axioms JsProof.Test262.ArrayProbes.sound
#print axioms JsProof.Test262.ArrayProbes.passOne

def sample (s : String) (strict : Bool) :=
  match lexAll s with
  | .ok ts => (parse ts).any (verify (some strict))
  | _ => false

theorem forward : sample "var arr=[6,7,8,9];\nObject.defineProperty(arr,\"2\",{get:function(){return 'kept';},configurable:false});\nObject.defineProperty(arr,\"0\",{get:function(){arr.length=1;return 'trigger';},configurable:true});\nassert.sameValue(arr.indexOf('kept'),2);" false = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayProbes.forward

theorem reverse : sample "var arr=[4,5,6,7,8];\nObject.defineProperty(arr,\"1\",{get:function(){return 'kept';},configurable:false});\nObject.defineProperty(arr,\"3\",{get:function(){arr.length=0;return 'trigger';},configurable:true});\nassert.sameValue(arr.lastIndexOf('kept'),1);" false = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayProbes.reverse

theorem forward_hole : sample "var arr=[7,,8,9];\nObject.defineProperty(arr,\"2\",{get:function(){return 'kept';},configurable:false});\nObject.defineProperty(arr,\"0\",{get:function(){arr.length=1;return 'trigger';},configurable:true});\nassert.sameValue(arr.indexOf('kept'),2);" false = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayProbes.forward_hole

theorem reject_early : sample "var arr=['kept',5,6,7,8];\nObject.defineProperty(arr,\"3\",{get:function(){return 'kept';},configurable:false});\nObject.defineProperty(arr,\"1\",{get:function(){arr.length=1;return 'trigger';},configurable:true});\nassert.sameValue(arr.indexOf('kept'),0);" false = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayProbes.reject_early

theorem reject_no_block : sample "var arr=[4,5,6,7,8];\nObject.defineProperty(arr,\"1\",{get:function(){return 'kept';},configurable:false});\nObject.defineProperty(arr,\"3\",{get:function(){arr.length=2;return 'trigger';},configurable:true});\nassert.sameValue(arr.lastIndexOf('kept'),1);" false = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayProbes.reject_no_block

theorem reject_replacement : sample "var arr=[7,0,4];\nObject.defineProperty(arr,\"1\",{get:function(){return 'kept';},configurable:true});\nObject.defineProperty(arr,\"0\",{get:function(){arr.length=1;return 'trigger';},configurable:true});\nassert.sameValue(arr.indexOf('kept'),1);" false = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayProbes.reject_replacement

theorem reject_answer : sample "var arr=[6,7,8,9];\nObject.defineProperty(arr,\"2\",{get:function(){return 'kept';},configurable:false});\nObject.defineProperty(arr,\"0\",{get:function(){arr.length=1;return 'trigger';},configurable:true});\nassert.sameValue(arr.indexOf('kept'),1);" false = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayProbes.reject_answer

theorem reject_mode : sample "var arr=[4,5,6,7,8];\nObject.defineProperty(arr,\"1\",{get:function(){return\n'kept';},configurable:false});\nObject.defineProperty(arr,\"3\",{get:function(){arr.length=0;return 'trigger';},configurable:true});\nassert.sameValue(arr.lastIndexOf('kept'),1);" false = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayProbes.reject_mode

#print axioms JsProof.Objects.ArraySearch.stop_error
#print axioms JsProof.Objects.ArraySearch.final_key
#print axioms JsProof.Objects.ArraySearch.Visits.type_error

#print axioms JsProof.Objects.Arrays.Barrier.evidence
#print axioms JsProof.Objects.Arrays.Barrier.writable
#print axioms JsProof.Objects.Arrays.Barrier.Evidence.sets
#print axioms JsProof.Objects.Arrays.Barrier.Evidence.both
#print axioms JsProof.Objects.Arrays.Barrier.Evidence.retains

theorem only_sloppy (p : Program) : verify (some true) p = false ∧ verify none p = false :=
  ⟨rfl,rfl⟩
#print axioms JsProof.Test262.ArrayProbes.only_sloppy
end JsProof.Test262.ArrayProbes
