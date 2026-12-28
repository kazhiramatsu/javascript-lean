import Test262ArrayCopy
import Test262Reflexivity

/-!
Independent checks for fresh allocation, ordinary methods and abrupt conversion.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayCopy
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

set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.ArrayCopy.lexAll
#print axioms JsProof.Test262.ArrayCopy.parse
#print axioms JsProof.Test262.ArrayCopy.verify
#print axioms JsProof.Test262.ArrayCopy.installed
#print axioms JsProof.Test262.ArrayCopy.fresh_array
#print axioms JsProof.Test262.ArrayCopy.converted
#print axioms JsProof.Test262.ArrayCopy.custom
#print axioms JsProof.Test262.ArrayCopy.invoke_iff
#print axioms JsProof.Test262.ArrayCopy.normal_iff
#print axioms JsProof.Test262.ArrayCopy.identity
#print axioms JsProof.Test262.ArrayCopy.prepared
#print axioms JsProof.Test262.ArrayCopy.checked_first
#print axioms JsProof.Test262.ArrayCopy.checked_second
#print axioms JsProof.Test262.ArrayCopy.installed_throw
#print axioms JsProof.Test262.ArrayCopy.both
#print axioms JsProof.Test262.ArrayCopy.compared
#print axioms JsProof.Test262.ArrayCopy.sized
#print axioms JsProof.Test262.ArrayCopy.nils
#print axioms JsProof.Test262.ArrayCopy.user
#print axioms JsProof.Test262.ArrayCopy.sound
#print axioms JsProof.Test262.ArrayCopy.passBoth

def sample (s : String) (helper : Bool) :=
  match lexAll s with
  | .ok ts => (parse ts).any (verify helper)
  | _ => false

theorem overridden : sample "var a=[9,1];a.constructor={};a.constructor[Symbol.species]=function(){}\nassert.sameValue(Object.getPrototypeOf(a.with(-1,7)),Array.prototype);var b=[5];Object.defineProperty(b,\"constructor\",{get(){throw new Test262Error(\"unused\");}});b.with(0,null);" false = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayCopy.overridden

theorem nullishTest : sample "assert.throws(TypeError,()=>{Array.prototype.toSorted.call(null);});assert.throws(TypeError,()=>{Array.prototype.toSpliced.call(undefined);});" false = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayCopy.nullishTest

theorem customThrown : sample "function MyError(){} var index={valueOf(){throw new MyError();}};assert.throws(MyError,function(){[1,3].with(index,8);});" false = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayCopy.customThrown

theorem convertedObject : sample "var arrayLike={length:{ valueOf:()=>1 },0:3,1:5,};assert.compareArray(Array.prototype.with.call(arrayLike,-1,6),[6]);" true = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayCopy.convertedObject

theorem ordered : sample "assert.compareArray(Array.prototype.toSorted.call({length:\"2\",0:3,1:0,2:4}),[0,3]);" true = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayCopy.ordered

theorem oneArgument : sample "assert.compareArray(Array.prototype.toSpliced.call({length:\"2\",0:99,1:92},1),[99]);" true = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayCopy.oneArgument

theorem splitThrow : sample "function MyError(){} var index={valueOf(){throw\nnew MyError();}};assert.throws(MyError,function(){[1,3].with(index,8);});" false = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayCopy.splitThrow

theorem stale : sample "var arrayLike={length:{ valueOf:()=>1 },0:3,1:5,};assert.compareArray(Array.prototype.with.call(arrayLike,-1,6),[3]);" true = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayCopy.stale

theorem wrongHelper : sample "var arrayLike={length:{ valueOf:()=>1 },0:3,1:5,};assert.compareArray(Array.prototype.with.call(arrayLike,-1,6),[6]);" false = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayCopy.wrongHelper

theorem noASI : sample "var a=[9,1];a.constructor={};a.constructor[Symbol.species]=function(){} assert.sameValue(Object.getPrototypeOf(a.with(-1,7)),Array.prototype);var b=[5];Object.defineProperty(b,\"constructor\",{get(){throw new Test262Error(\"unused\");}});b.with(0,null);" false = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayCopy.noASI

theorem wrongReceiver : sample "var a=[9,1];a.constructor={};a.constructor[Symbol.species]=function(){}\nassert.sameValue(Object.getPrototypeOf(a.with(-1,7)),Array.prototype);var b=[5];Object.defineProperty(b,\"constructor\",{get(){throw new Test262Error(\"unused\");}});a.with(0,null);" false = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayCopy.wrongReceiver

#print axioms JsProof.Objects.ArrayRange.Copying.append
#print axioms JsProof.Objects.ArrayRange.Copying.dense
#print axioms JsProof.Objects.ArrayRange.Copying.constants
#print axioms JsProof.Objects.ArrayRange.Copying.backwards
#print axioms JsProof.Objects.ArrayRange.Copying.spliced
#print axioms JsProof.Objects.ArrayRange.Copying.replaced
#print axioms JsProof.Objects.ArrayRange.Copying.omitted
#print axioms JsProof.Objects.ArrayRange.Copying.no_old_value
#print axioms JsProof.Objects.ArrayRange.Copying.transfers
#print axioms JsProof.Objects.ArrayRange.Copying.descending
#print axioms JsProof.Objects.ArrayRange.Copying.cut
#print axioms JsProof.Objects.ArrayRange.Copying.substitute
end JsProof.Test262.ArrayCopy
