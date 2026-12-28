import Test262TypedCallbackDetach
import Test262Reflexivity

/-!
Detachment, call counts, seed handling and strict token rejection.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedCallbackDetach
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

#print axioms JsProof.Test262.TypedCallbackDetach.lexAll
#print axioms JsProof.Test262.TypedCallbackDetach.parse
#print axioms JsProof.Test262.TypedCallbackDetach.verify
#print axioms JsProof.Test262.TypedCallbackDetach.detached
#print axioms JsProof.Test262.TypedCallbackDetach.sound
#print axioms JsProof.Test262.TypedCallbackDetach.passBoth

def sample (s : String) :=
  match lexAll s with
  | .ok ts => (parse ts).any verify
  | _ => false

theorem bigMap : sample "testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var loops=0;var sample=new TA(makeCtorArg(3));sample.map(function(){if(loops===0){$DETACHBUFFER(sample.buffer);}loops++;return true;});assert.sameValue(loops,3);},null,null,[\"immutable\"]);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedCallbackDetach.bigMap

theorem right : sample "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([5,3]));var loops=0;sample.reduceRight(function(){if(loops===0){$DETACHBUFFER(sample.buffer);}loops++;},0);assert.sameValue(loops,2);},null,null,[\"immutable\"]);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedCallbackDetach.right

theorem everyStop : sample "testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var loops=0;var sample=new TA(makeCtorArg(3));sample.every(function(){if(loops===0){$DETACHBUFFER(sample.buffer);}loops++;return false;});assert.sameValue(loops,1);},null,null,[\"immutable\"]);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedCallbackDetach.everyStop

theorem earlyBad : sample "testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var loops=0;var sample=new TA(makeCtorArg(3));sample.some(function(){if(loops===0){$DETACHBUFFER(sample.buffer);}loops++;return true;});assert.sameValue(loops,3);},null,null,[\"immutable\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedCallbackDetach.earlyBad

theorem notStrict : sample "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([5,3]));var loops=0;sample.reduceRight(function(){if(loops==0){$DETACHBUFFER(sample.buffer);}loops++;},0);assert.sameValue(loops,2);},null,null,[\"immutable\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedCallbackDetach.notStrict

theorem line : sample "testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var loops=0;var sample=new TA(makeCtorArg(3));sample.map(function(){if(loops===0){$DETACHBUFFER(sample.buffer);}loops\n++;return true;});assert.sameValue(loops,3);},null,null,[\"immutable\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedCallbackDetach.line

theorem missSeed : sample "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([5,3]));var loops=0;sample.reduceRight(function(){if(loops===0){$DETACHBUFFER(sample.buffer);}loops++;});assert.sameValue(loops,2);},null,null,[\"immutable\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedCallbackDetach.missSeed

theorem offByOne : sample "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([5,3]));var loops=0;sample.reduceRight(function(){if(loops===0){$DETACHBUFFER(sample.buffer);}loops++;},0);assert.sameValue(loops,1);},null,null,[\"immutable\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedCallbackDetach.offByOne
end JsProof.Test262.TypedCallbackDetach
