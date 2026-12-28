import Test262TypedJoin
import Test262Reflexivity

/-!
Ordered checks, preserved state on failure and parser controls.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedJoin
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
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096

#print axioms JsProof.Objects.TypedArrays.Join.ready
#print axioms JsProof.Objects.TypedArrays.Join.joined_iff
#print axioms JsProof.Objects.TypedArrays.Join.deterministic
#print axioms JsProof.Objects.TypedArrays.Join.abrupt
#print axioms JsProof.Objects.TypedArrays.Join.type_error
#print axioms JsProof.Objects.TypedArrays.Join.empty
#print axioms JsProof.Objects.TypedArrays.Join.normal
#print axioms JsProof.Test262.TypedJoin.lexAll
#print axioms JsProof.Test262.TypedJoin.parse
#print axioms JsProof.Test262.TypedJoin.verify
#print axioms JsProof.Test262.TypedJoin.digit
#print axioms JsProof.Test262.TypedJoin.element
#print axioms JsProof.Test262.TypedJoin.readFrom
#print axioms JsProof.Test262.TypedJoin.ReadFrom.tail
#print axioms JsProof.Test262.TypedJoin.visited
#print axioms JsProof.Test262.TypedJoin.delimiter_eq
#print axioms JsProof.Test262.TypedJoin.fallback
#print axioms JsProof.Test262.TypedJoin.custom
#print axioms JsProof.Test262.TypedJoin.blank
#print axioms JsProof.Test262.TypedJoin.throwing
#print axioms JsProof.Test262.TypedJoin.fails
#print axioms JsProof.Test262.TypedJoin.symbol
#print axioms JsProof.Test262.TypedJoin.joined
#print axioms JsProof.Test262.TypedJoin.lookup
#print axioms JsProof.Test262.TypedJoin.observed
#print axioms JsProof.Test262.TypedJoin.indexed
#print axioms JsProof.Test262.TypedJoin.visit
#print axioms JsProof.Test262.TypedJoin.verified
#print axioms JsProof.Test262.TypedJoin.passBoth

def probe (s : String) :=
  match lexAll s with
  | .ok ts => (parse ts).any verify
  | _ => false

theorem observedValues : probe "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([2,3]));var result;result=sample.join(\",\");assert.sameValue(result,\"2,3\");result=sample.join({toString:undefined,valueOf:function(){return \"-\";}});assert.sameValue(result,\"2-3\");});" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedJoin.observedValues

theorem abruptEmpty : probe "var obj={toString:function(){throw new Test262Error();}};testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg(0));assert.throws(Test262Error,function(){sample.join(obj);});});" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedJoin.abruptEmpty

theorem emptyText : probe "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg(0));assert.sameValue(sample.join(\"abc\"),\"\");});" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedJoin.emptyText

theorem bigList : probe "testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([2n,3n]));var result=sample.join();assert.sameValue(result,\"2,3\");});" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedJoin.bigList

theorem wrongOutput : probe "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([2,3]));var result;result=sample.join(\",\");assert.sameValue(result,\"2,3\");result=sample.join({toString:undefined,valueOf:function(){return \"-\";}});assert.sameValue(result,\"2,3\");});" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedJoin.wrongOutput

theorem wrongThrow : probe "var obj={toString:function(){throw new Test262Error();}};testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg(0));assert.throws(TypeError,function(){sample.join(obj);});});" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedJoin.wrongThrow
end JsProof.Test262.TypedJoin
