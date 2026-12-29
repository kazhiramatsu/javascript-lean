import Test262TypedLocaleFormat
import Test262Reflexivity

/-!
Ordered checks, preserved state on failure and parser controls.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedLocaleFormat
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
open TypedArrays.Locale (Ran)
open ArrayJoin (Plan Visits)
open TypedRange (Indexed Lookup)
open TypedArrayBrands (Entry resolve)
open Conversion (toStringKey valueOfKey)
open TypedJoin (ReadFrom)

open TypedArrays.Locale (formed from_pieces)
open ArrayJoin (Picks render)
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096


#print axioms JsProof.Objects.TypedArrays.Locale.prefix_length
#print axioms JsProof.Objects.TypedArrays.Locale.formed
#print axioms JsProof.Objects.TypedArrays.Locale.from_pieces
#print axioms JsProof.Test262.TypedLocaleFormat.lexAll
#print axioms JsProof.Test262.TypedLocaleFormat.parse
#print axioms JsProof.Test262.TypedLocaleFormat.verify
#print axioms JsProof.Test262.TypedLocaleFormat.Literal.created
#print axioms JsProof.Test262.TypedLocaleFormat.Literal.reads
#print axioms JsProof.Test262.TypedLocaleFormat.Literal.makes
#print axioms JsProof.Test262.TypedLocaleFormat.single
#print axioms JsProof.Test262.TypedLocaleFormat.ordered
#print axioms JsProof.Test262.TypedLocaleFormat.returned
#print axioms JsProof.Test262.TypedLocaleFormat.avoided
#print axioms JsProof.Test262.TypedLocaleFormat.term
#print axioms JsProof.Test262.TypedLocaleFormat.expressed
#print axioms JsProof.Test262.TypedLocaleFormat.visit
#print axioms JsProof.Test262.TypedLocaleFormat.verified
#print axioms JsProof.Test262.TypedLocaleFormat.passBoth

def probeScript (s : String) :=
  match lexAll s with
  | .ok ts => (parse ts).any verify
  | _ => false

theorem internal : probeScript "var getCalls=0;var desc={get:function getLen(){getCalls++;return 0;}};Object.defineProperty(TypedArray.prototype,\"length\",desc);testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([1,2]));Object.defineProperty(TA.prototype,\"length\",desc);Object.defineProperty(sample,\"length\",desc);sample.toLocaleString();assert.sameValue(getCalls,0);},null,[\"passthrough\"]);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedLocaleFormat.internal

theorem stable : probeScript "var separator=['',''].toLocaleString();var arr=[7,0,9];testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg(arr));var expected=sample[0].toLocaleString().toString()+separator+sample[1].toLocaleString().toString()+separator+sample[2].toLocaleString().toString();assert.sameValue(sample.toLocaleString(),expected);});" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedLocaleFormat.stable

theorem wrongUse : probeScript "var getCalls=0;var desc={get:function getLen(){getCalls++;return 0;}};Object.defineProperty(TypedArray.prototype,\"length\",desc);testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([1,2]));Object.defineProperty(TA.prototype,\"length\",desc);Object.defineProperty(sample,\"length\",desc);sample.toLocaleString();assert.sameValue(getCalls,2);},null,[\"passthrough\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedLocaleFormat.wrongUse

theorem missingMethod : probeScript "var getCalls=0;var desc={get:function getLen(){getCalls++;return 0;}};Object.defineProperty(TypedArray.prototype,\"length\",desc);testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([1,2]));Object.defineProperty(TA.prototype,\"length\",desc);Object.defineProperty(sample,\"length\",desc);sample.toString();assert.sameValue(getCalls,0);},null,[\"passthrough\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedLocaleFormat.missingMethod

theorem changedIndex : probeScript "var separator=['',''].toLocaleString();var arr=[7,0,9];testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg(arr));var expected=sample[0].toLocaleString().toString()+separator+sample[1].toLocaleString().toString()+separator+sample[1].toLocaleString().toString();assert.sameValue(sample.toLocaleString(),expected);});" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedLocaleFormat.changedIndex

theorem ignored : probeScript "var separator=['',''].toLocaleString();var arr=[7,0];testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg(arr));var expected=sample[0].toLocaleString().toString()+separator+sample[1].toLocaleString().toString()+separator+sample[2].toLocaleString().toString();assert.sameValue(sample.toLocaleString(),expected);});" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedLocaleFormat.ignored
end JsProof.Test262.TypedLocaleFormat
