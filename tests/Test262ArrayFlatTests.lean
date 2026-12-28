import Test262ArrayFlat
import Test262ArrayFlatBridge
import Test262Reflexivity

/-!
Synthetic controls for nesting, identity, mapper completion and strict this.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayFlat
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

open Compound.ArithmeticNumber (sum product)

set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.ArrayFlat.lexAll
#print axioms JsProof.Test262.ArrayFlat.parse
#print axioms JsProof.Test262.ArrayFlat.verify
#print axioms JsProof.Test262.ArrayFlat.written
#print axioms JsProof.Test262.ArrayFlat.read
#print axioms JsProof.Test262.ArrayFlat.actual_length
#print axioms JsProof.Test262.ArrayFlat.actual_slot
#print axioms JsProof.Test262.ArrayFlat.built
#print axioms JsProof.Test262.ArrayFlat.invoked
#print axioms JsProof.Test262.ArrayFlat.bound
#print axioms JsProof.Test262.ArrayFlat.this_preserved
#print axioms JsProof.Test262.ArrayFlat.count_before_throw
#print axioms JsProof.Test262.ArrayFlat.strict_required
#print axioms JsProof.Test262.ArrayFlat.coerced
#print axioms JsProof.Test262.ArrayFlat.skips_constructor
#print axioms JsProof.Test262.ArrayFlat.dispatched
#print axioms JsProof.Test262.ArrayFlat.call_iff
#print axioms JsProof.Test262.ArrayFlat.Call.Ran.fixed
#print axioms JsProof.Test262.ArrayFlat.evaluated
#print axioms JsProof.Test262.ArrayFlat.compared
#print axioms JsProof.Test262.ArrayFlat.checked
#print axioms JsProof.Test262.ArrayFlat.available
#print axioms JsProof.Test262.ArrayFlat.caught
#print axioms JsProof.Test262.ArrayFlat.step
#print axioms JsProof.Test262.ArrayFlat.complete
#print axioms JsProof.Test262.ArrayFlat.Executes.append
#print axioms JsProof.Test262.ArrayFlat.sound
#print axioms JsProof.Test262.ArrayFlat.passBoth
#print axioms JsProof.Test262.ArrayFlat.passStrict

def sample (s : String) (helper : Flavor) :=
  match lexAll s with
  | .ok ts => (parse ts).any (verify helper)
  | _ => false

theorem deep : sample "var b = [7]; assert.compareArray([[[b]]].flat(Number.POSITIVE_INFINITY), [7]);" .compare = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayFlat.deep

theorem clamped : sample "var b = [9]; assert.compareArray([b].flat({}), [b]);" .compare = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayFlat.clamped

theorem identities : sample "var a = {}, b = {}; assert.compareArray([[a]].flat(), [b]);" .compare = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayFlat.identities

theorem argumentSlots : sample "function getArgumentsObject(){return arguments;} var a = getArgumentsObject([5], [6]); assert.compareArray([].flat.call(a), [5,6]);" .compare = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayFlat.argumentSlots

theorem nested : sample "var result = [4].flatMap(function(x){return [[x * 3]];}); assert.compareArray(result[0],[12]);" .compare = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayFlat.nested

theorem notRecursive : sample "assert.compareArray([4].flatMap(function(x){return [[x * 3]];}), [12]);" .compare = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayFlat.notRecursive

theorem callbackRaised : sample "var callcount = 0; assert.throws(Test262Error, function(){[5].flatMap(() => { callcount += 1; throw new Test262Error; });}); assert.sameValue(callcount,1);" .bare = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayFlat.callbackRaised

theorem missingMapper : sample "assert.throws(TypeError, function(){[8].flatMap(false);});" .bare = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayFlat.missingMapper

theorem nullBasis : sample "assert.throws(TypeError,function(){[].flat(Object.create(null));});" .bare = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayFlat.nullBasis

theorem strictReceiver : sample "assert.compareArray([5].flatMap(function(){return [this];}, 44),[44]);" .strict = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayFlat.strictReceiver

theorem missingFlag : sample "assert.compareArray([5].flatMap(function(){return [this];}, 44),[44]);" .compare = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayFlat.missingFlag

theorem noSplit : sample "assert.compareArray([4].flatMap(function(x){return\n[x,x*2];}), [4,8]);" .compare = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayFlat.noSplit

#print axioms JsProof.Objects.ArrayFlat.walk_iff

#print axioms JsProof.Objects.ArrayFlat.Walk.transport
#print axioms JsProof.Objects.ArrayFlat.Walk.progress
#print axioms JsProof.Objects.ArrayFlat.place_iff
#print axioms JsProof.Objects.ArrayFlat.expand_iff

#print axioms JsProof.Objects.ArrayFlat.mapper_iff
#print axioms JsProof.Objects.ArrayFlat.frame_iff

#print axioms JsProof.Objects.ArrayFlat.descend_iff
#print axioms JsProof.Objects.ArrayFlat.into_iff
#print axioms JsProof.Objects.ArrayFlat.over_width
#print axioms JsProof.Objects.ArrayFlat.empty
#print axioms JsProof.Objects.ArrayFlat.then_mono
#print axioms JsProof.Objects.ArrayFlat.expand_mono
#print axioms JsProof.Objects.ArrayFlat.mapped_mono
#print axioms JsProof.Objects.ArrayFlat.frame_mono
#print axioms JsProof.Objects.ArrayFlat.descend_mono
#print axioms JsProof.Objects.ArrayFlat.into_mono
#print axioms JsProof.Objects.ArrayFlat.stable
#print axioms JsProof.Objects.ArrayFlat.unique
#print axioms JsProof.Objects.ArrayFlat.placed_one
#print axioms JsProof.Objects.ArrayFlat.place_advances
#print axioms JsProof.Objects.ArrayFlat.expanded_advances
#print axioms JsProof.Objects.ArrayFlat.mapped_advances
#print axioms JsProof.Objects.ArrayFlat.walk_advances
#print axioms JsProof.Objects.ArrayFlat.frame_grows
#print axioms JsProof.Objects.ArrayFlat.descend_grows
#print axioms JsProof.Objects.ArrayFlat.into_grows
#print axioms JsProof.Objects.ArrayFlat.zero_depth
#print axioms JsProof.Objects.ArrayFlat.positive_infinity
#print axioms JsProof.Objects.ArrayFlat.clamped_negative
#print axioms JsProof.Objects.ArrayFlat.finish_iff
#print axioms JsProof.Objects.ArrayFlat.start_iff
#print axioms JsProof.Objects.ArrayFlat.invoke_iff
#print axioms JsProof.Objects.ArrayFlat.Executes.relax
#print axioms JsProof.Objects.ArrayFlat.Executes.deterministic
#print axioms JsProof.Objects.ArrayFlat.mapper_at_depth_one
#print axioms JsProof.Objects.ArrayFlat.length_first
#print axioms JsProof.Objects.ArrayFlat.noncallable
#print axioms JsProof.Test262.ArrayFlat.Legacy.walk_eq
#print axioms JsProof.Test262.ArrayFlat.Legacy.inner_eq
#print axioms JsProof.Test262.ArrayFlat.Legacy.expand_eq
#print axioms JsProof.Test262.ArrayFlat.Legacy.finish_eq
#print axioms JsProof.Test262.ArrayFlat.Legacy.flatten_eq
#print axioms JsProof.Test262.ArrayFlat.Legacy.flatten_iff
end JsProof.Test262.ArrayFlat
