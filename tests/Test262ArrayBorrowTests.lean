import Test262ArrayBorrow
import Test262Reflexivity

/-!
Independent checks for borrowed calls and preserved mutations.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayBorrow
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

set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.ArrayBorrow.lexAll
#print axioms JsProof.Test262.ArrayBorrow.parse
#print axioms JsProof.Test262.ArrayBorrow.verify
#print axioms JsProof.Test262.ArrayBorrow.installed
#print axioms JsProof.Test262.ArrayBorrow.string_lookup
#print axioms JsProof.Test262.ArrayBorrow.written
#print axioms JsProof.Test262.ArrayBorrow.deleted
#print axioms JsProof.Test262.ArrayBorrow.reject
#print axioms JsProof.Test262.ArrayBorrow.threaded
#print axioms JsProof.Test262.ArrayBorrow.defaults
#print axioms JsProof.Test262.ArrayBorrow.same_size
#print axioms JsProof.Test262.ArrayBorrow.edited
#print axioms JsProof.Test262.ArrayBorrow.prior_write
#print axioms JsProof.Test262.ArrayBorrow.matched
#print axioms JsProof.Test262.ArrayBorrow.sorted
#print axioms JsProof.Test262.ArrayBorrow.effected
#print axioms JsProof.Test262.ArrayBorrow.completed
#print axioms JsProof.Test262.ArrayBorrow.sound
#print axioms JsProof.Test262.ArrayBorrow.passBoth

def sample (s : String) (helper : Bool) :=
  match lexAll s with
  | .ok ts => (parse ts).any (verify helper)
  | _ => false

theorem writable : sample "assert.throws(TypeError, () => {Array.prototype.push.call(\"x\", 4, \"abc\");});" false = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayBorrow.writable

theorem surrogate : sample "assert.throws(TypeError, () => {Array.prototype.pop.call(\"x\\ud800\");});" false = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayBorrow.surrogate

theorem locked_descriptor : sample "assert.throws(TypeError, () => {Array.prototype.shift.call(Object.defineProperty({},\"length\",{writable:false}));});" false = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayBorrow.locked_descriptor

theorem boxing : sample "assert([].sort.call(5n) instanceof BigInt); assert([].sort.call(Symbol()) instanceof Symbol);" false = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayBorrow.boxing

theorem mismatch : sample "assert([].sort.call(0) instanceof BigInt);" false = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayBorrow.mismatch

theorem notThrown : sample "assert.throws(TypeError, function(){[].sort.call(true);});" false = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayBorrow.notThrown

theorem prototype : sample "Boolean.prototype.length=2; Boolean.prototype[1]=\"q\";assert.compareArray(Array.prototype.with.call(false,-2,8), [8,\"q\"]);delete Boolean.prototype.length;assert.throws(RangeError,()=>Array.prototype.with.call(true,1,7));" true = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayBorrow.prototype

theorem stale : sample "Boolean.prototype.length=1;delete Boolean.prototype.length;assert.compareArray(Array.prototype.with.call(false,0,8), [8]);" true = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayBorrow.stale

theorem requiresHelper : sample "Boolean.prototype.length=1;assert.compareArray(Array.prototype.with.call(false,0,8), [8]);" false = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayBorrow.requiresHelper

theorem extra : sample "assert.throws(TypeError, () => {Array.prototype.unshift.call(\"x\");});x()" false = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayBorrow.extra

theorem partial_push :
    (ArrayUpdate.invoke ops.edit ends ⟨.ends .push,str "r",[num 6]⟩ 24).any
      (fun out => decide (out.1 = .typeError) &&
        checkedField out.2 ends.nodes.length (indexKey 1) (num 6) &&
        checkedField out.2 ends.nodes.length lengthKey (num 1)) = true := by kernel_rfl

#print axioms JsProof.Test262.ArrayBorrow.partial_push
end JsProof.Test262.ArrayBorrow
