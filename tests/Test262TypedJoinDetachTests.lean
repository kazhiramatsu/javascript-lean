import Test262TypedJoinDetach
import Test262Reflexivity

/-!
Ordered checks, preserved state on failure and parser controls.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedJoinDetach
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
open TypedArraySetup (Detached)
open TypedJoin (ReadFrom fold)
open TypedRange (Lookup)
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096


#print axioms JsProof.Test262.TypedJoinDetach.lexAll
#print axioms JsProof.Test262.TypedJoinDetach.parse
#print axioms JsProof.Test262.TypedJoinDetach.verify
#print axioms JsProof.Test262.TypedJoinDetach.single
#print axioms JsProof.Test262.TypedJoinDetach.delimiter
#print axioms JsProof.Test262.TypedJoinDetach.executed
#print axioms JsProof.Test262.TypedJoinDetach.repeated
#print axioms JsProof.Test262.TypedJoinDetach.missing
#print axioms JsProof.Test262.TypedJoinDetach.verified
#print axioms JsProof.Test262.TypedJoinDetach.passBoth

def probe (s : String) :=
  match lexAll s with
  | .ok ts => (parse ts).any verify
  | _ => false

theorem oneRemainingSeparator : probe "testWithTypedArrayConstructors(function(TA,makeCtorArg){const sample=new TA(makeCtorArg([2,1]));const separator={toString(){$DETACHBUFFER(sample.buffer);return \"!\";}};assert.sameValue(sample.join(separator),\"!\");},null,null,[\"immutable\"]);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedJoinDetach.oneRemainingSeparator

theorem wrongCount : probe "testWithTypedArrayConstructors(function(TA,makeCtorArg){const sample=new TA(makeCtorArg([2,1]));const separator={toString(){$DETACHBUFFER(sample.buffer);return \"!\";}};assert.sameValue(sample.join(separator),\"\");},null,null,[\"immutable\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedJoinDetach.wrongCount

theorem asi : probe "testWithTypedArrayConstructors(function(TA,makeCtorArg){const sample=new TA(makeCtorArg([2,1]));const separator={toString(){$DETACHBUFFER(sample.buffer);return\n\"!\";}};assert.sameValue(sample.join(separator),\"!\");},null,null,[\"immutable\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedJoinDetach.asi

theorem differentBuffer : probe "testWithTypedArrayConstructors(function(TA,makeCtorArg){const sample=new TA(makeCtorArg([2,1]));const separator={toString(){$DETACHBUFFER(other.buffer);return \"!\";}};assert.sameValue(sample.join(separator),\"!\");},null,null,[\"immutable\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedJoinDetach.differentBuffer
end JsProof.Test262.TypedJoinDetach
