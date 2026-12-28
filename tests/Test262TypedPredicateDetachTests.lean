import Test262TypedPredicateDetach
import Test262Reflexivity

/-!
Detachment, call counts, seed handling and strict token rejection.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedPredicateDetach
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayStates (targetId callbackId firstId secondId target)
open TypedArrayIndex (Sample Prepared Snapshot)
open ByteConversions (Column atIndex)
open ArrayCallback (Method Invocation Trail)
open KeyedTable.Read (take word text datum Reader Atom)
open Assignments (ascii)
open TypedCallback (Call Check Query)
open TypedCallback.Read (family named finish raises simple same method checks logInit
  expected binding index logTest ret close)

open TypedCallbackChange (Step Task Ran)
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.TypedPredicateDetach.lexAll
#print axioms JsProof.Test262.TypedPredicateDetach.parse
#print axioms JsProof.Test262.TypedPredicateDetach.verify
#print axioms JsProof.Test262.TypedPredicateDetach.sound
#print axioms JsProof.Test262.TypedPredicateDetach.passBoth

def sample (s : String) :=
  match lexAll s with
  | .ok ts => (parse ts).any verify
  | _ => false

theorem lastSlot : sample "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([5,3]));var loops=0;sample.findLastIndex(function(){if(loops===0){$DETACHBUFFER(sample.buffer);}loops++;});assert.sameValue(loops,2);},null,null,[\"immutable\"]);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedPredicateDetach.lastSlot

theorem badCount : sample "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([5,3]));var loops=0;sample.findLastIndex(function(){if(loops===0){$DETACHBUFFER(sample.buffer);}loops++;});assert.sameValue(loops,1);},null,null,[\"immutable\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedPredicateDetach.badCount

theorem otherGroup : sample "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([5,3]));var loops=0;sample.some(function(){if(loops===0){$DETACHBUFFER(sample.buffer);}loops++;});assert.sameValue(loops,2);},null,null,[\"immutable\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedPredicateDetach.otherGroup
end JsProof.Test262.TypedPredicateDetach
