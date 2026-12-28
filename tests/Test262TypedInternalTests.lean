import Test262TypedInternal
import Test262Reflexivity

/-!
Ordered checks, preserved state on failure and parser controls.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedInternal
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness View)
open TypedArrayFamily (Family Factory Features)
open TypedArraySetup (factories tracks)
open TypedArrayStates (Layout bufferId targetId)
open ByteConversions (Column atIndex)
open DataViews (Bytes)
open TypedArrayIndex (Snapshot)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts)
open TypedCallback.Read (binding raises simple same finish nat increment)
open TypedSpecies (Input original)
open TypedWindow (Roster roster)
open TypedArrays.Join (Joined)
open ArrayJoin (Plan Visits)
open TypedRange (Indexed Sequence sequence)
open TypedCallbackLength (Installation Shadow parent concrete installation chain)
open TypedCallbackLength.Read (prologue namedDescriptor proto view fixedFactory)
open Properties (Applied)
open Assign (lengthKey)
open TypedArrays.Window (Method Request Span Bound)
open TypedWindow (output rebase post)
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096


#print axioms JsProof.Test262.TypedInternal.lexAll
#print axioms JsProof.Test262.TypedInternal.parse
#print axioms JsProof.Test262.TypedInternal.verify
#print axioms JsProof.Test262.TypedInternal.preserved
#print axioms JsProof.Test262.TypedInternal.installed
#print axioms JsProof.Test262.TypedInternal.different
#print axioms JsProof.Test262.TypedInternal.outside
#print axioms JsProof.Test262.TypedInternal.untouched
#print axioms JsProof.Test262.TypedInternal.typedReads
#print axioms JsProof.Test262.TypedInternal.done
#print axioms JsProof.Test262.TypedInternal.verified
#print axioms JsProof.Test262.TypedInternal.passBoth

def probe (s : String) :=
  match lexAll s with
  | .ok ts => (parse ts).any verify
  | _ => false

theorem ordinaryCopy : probe "var getCalls=0;var desc={get:function getLen(){getCalls++;return 0;}};Object.defineProperty(TypedArray.prototype,\"length\",desc);testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([1,2]));Object.defineProperty(TA.prototype,\"length\",desc);Object.defineProperty(sample,\"length\",desc);var result=sample.slice();assert.sameValue(getCalls,0);assert.sameValue(result[0],1);assert.sameValue(result[1],2);assert.sameValue(result.hasOwnProperty(2),false);},null,[\"passthrough\"]);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedInternal.ordinaryCopy

theorem implicitJoin : probe "var getCalls=0;var desc={get:function getLen(){getCalls++;return 0;}};Object.defineProperty(TypedArray.prototype,\"length\",desc);testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([1,2]));Object.defineProperty(TA.prototype,\"length\",desc);Object.defineProperty(sample,\"length\",desc);var result=sample.join();assert.sameValue(getCalls,0);assert.notSameValue(result,\"\");},null,[\"passthrough\"]);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedInternal.implicitJoin

theorem getterHit : probe "var getCalls=0;var desc={get:function getLen(){getCalls++;return 0;}};Object.defineProperty(TypedArray.prototype,\"length\",desc);testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([1,2]));Object.defineProperty(TA.prototype,\"length\",desc);Object.defineProperty(sample,\"length\",desc);var result=sample.slice();assert.sameValue(getCalls,1);assert.sameValue(result[0],1);assert.sameValue(result[1],2);assert.sameValue(result.hasOwnProperty(2),false);},null,[\"passthrough\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedInternal.getterHit

theorem omittedFilter : probe "var getCalls=0;var desc={get:function getLen(){getCalls++;return 0;}};Object.defineProperty(TypedArray.prototype,\"length\",desc);testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([1,2]));Object.defineProperty(TA.prototype,\"length\",desc);Object.defineProperty(sample,\"length\",desc);var result=sample.join();assert.sameValue(getCalls,0);assert.notSameValue(result,\"\");});" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedInternal.omittedFilter

theorem emptyString : probe "var getCalls=0;var desc={get:function getLen(){getCalls++;return 0;}};Object.defineProperty(TypedArray.prototype,\"length\",desc);testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([ ]));Object.defineProperty(TA.prototype,\"length\",desc);Object.defineProperty(sample,\"length\",desc);var result=sample.join();assert.sameValue(getCalls,0);assert.notSameValue(result,\"\");},null,[\"passthrough\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedInternal.emptyString
end JsProof.Test262.TypedInternal
