import Test262TypedSearchDetach
import Test262Reflexivity

/-!
Forward and reverse windows, omitted and explicit arguments, and detachment controls.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSearch
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayStates (Layout target targetId bufferId)
open TypedArrayIndex (Sample Prepared Snapshot)
open ByteConversions (Column atIndex)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts FamilyZero)
open TypedCallback.Read (binding raises simple same finish array nat)
open TypedCtorProto.Read (ending)

open ArraySearch (Method Window Offset)
open TypedArrays.Search (Backing Input SnapshotOf observe run Invoked)
open TypedArrayIndex (Valid Classified route has fetch)
open TypedCtorNew (Made Source)

set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.TypedSearch.lexAll
#print axioms JsProof.Test262.TypedSearch.parse
#print axioms JsProof.Test262.TypedSearch.verify
#print axioms JsProof.Test262.TypedSearch.key0
#print axioms JsProof.Test262.TypedSearch.key1
#print axioms JsProof.Test262.TypedSearch.key2
#print axioms JsProof.Test262.TypedSearch.key3
#print axioms JsProof.Test262.TypedSearch.key4
#print axioms JsProof.Test262.TypedSearch.key5
#print axioms JsProof.Test262.TypedSearch.key6
#print axioms JsProof.Test262.TypedSearch.key7
#print axioms JsProof.Test262.TypedSearch.key8
#print axioms JsProof.Test262.TypedSearch.key9
#print axioms JsProof.Test262.TypedSearch.checked
#print axioms JsProof.Test262.TypedSearch.key_proof
#print axioms JsProof.Test262.TypedSearch.got
#print axioms JsProof.Test262.TypedSearch.lost
#print axioms JsProof.Test262.TypedSearch.stable
#print axioms JsProof.Test262.TypedSearch.converted
#print axioms JsProof.Test262.TypedSearch.Needle.ready
#print axioms JsProof.Test262.TypedSearch.captures
#print axioms JsProof.Test262.TypedSearch.Call.proved
#print axioms JsProof.Test262.TypedSearch.roster
#print axioms JsProof.Test262.TypedSearch.member
#print axioms JsProof.Test262.TypedSearch.Data.corresponds
#print axioms JsProof.Test262.TypedSearch.Data.prepared
#print axioms JsProof.Test262.TypedSearch.installed
#print axioms JsProof.Test262.TypedSearch.stored
#print axioms JsProof.Test262.TypedSearch.slot
#print axioms JsProof.Test262.TypedSearch.queries
#print axioms JsProof.Test262.TypedSearch.sequence
#print axioms JsProof.Test262.TypedSearch.ordered
#print axioms JsProof.Test262.TypedSearch.verified
#print axioms JsProof.Test262.TypedSearch.both
#print axioms JsProof.Test262.TypedSearch.passBoth
#print axioms JsProof.Objects.TypedArrays.Search.missing
#print axioms JsProof.Objects.TypedArrays.Search.stop
#print axioms JsProof.Objects.TypedArrays.Search.traverse
#print axioms JsProof.Objects.TypedArrays.Search.matched
#print axioms JsProof.Objects.TypedArrays.Search.Matched.unique
#print axioms JsProof.Objects.TypedArrays.Search.Matched.first
#print axioms JsProof.Objects.TypedArrays.Search.Matched.none
#print axioms JsProof.Objects.TypedArrays.Search.replay
#print axioms JsProof.Objects.TypedArrays.Search.Invoked.runs
#print axioms JsProof.Objects.TypedArrays.Search.Invoked.unique
#print axioms JsProof.Objects.TypedArrays.Search.run_iff
#print axioms JsProof.Objects.TypedArrays.Search.empty_ignores
#print axioms JsProof.Test262.TypedSearchDetach.passBoth

def sample (host : Bool) (s : String) :=
  match lexAll s with
  | .ok ts => (parse ts).any (check host)
  | _ => false

theorem forward : sample false "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample = new TA(makeCtorArg([5,7,5]));assert.sameValue(sample.indexOf(5,1),2);assert.sameValue(sample.includes(7,-1),false);});" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedSearch.forward

theorem released : sample true "testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){const sample=new TA(makeCtorArg([8n,3n])); const fromIndex={valueOf(){ $DETACHBUFFER(sample.buffer); return 0; }}; assert.sameValue(sample.includes(undefined,fromIndex),true);}, null,null,[\"immutable\"]);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedSearch.released

theorem reverse : sample false "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample = new TA(makeCtorArg([5,7,5]));assert.sameValue(sample.lastIndexOf(5),2); assert.sameValue(sample.lastIndexOf(5,undefined),0);});" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedSearch.reverse

theorem skipReleased : sample true "testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){const sample=new TA(makeCtorArg([8n,3n])); const fromIndex={valueOf(){ $DETACHBUFFER(sample.buffer); return 0; }}; assert.sameValue(sample.lastIndexOf(undefined,fromIndex),-1);}, null,null,[\"immutable\"]);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedSearch.skipReleased

theorem zero : sample false "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample = new TA(makeCtorArg(2));assert.sameValue(sample.indexOf(0n),-1);assert.sameValue(sample.includes(-0),true);});" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedSearch.zero

theorem noRelease : sample false "testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){const sample=new TA(makeCtorArg([8n,3n])); const fromIndex={valueOf(){ $DETACHBUFFER(sample.buffer); return 0; }}; assert.sameValue(sample.includes(undefined,fromIndex),true);}, null,null,[\"immutable\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedSearch.noRelease

theorem noMatch : sample true "testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){const sample=new TA(makeCtorArg([8n,3n])); const fromIndex={valueOf(){ $DETACHBUFFER(sample.buffer); return 0; }}; assert.sameValue(sample.indexOf(undefined,fromIndex),0);}, null,null,[\"immutable\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedSearch.noMatch

theorem wrongReverse : sample false "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample = new TA(makeCtorArg([5,7,5]));assert.sameValue(sample.lastIndexOf(5),0);});" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedSearch.wrongReverse

theorem wrongValue : sample false "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample = new TA(makeCtorArg([5,7,5]));assert.sameValue(sample.includes(7,2),true);});" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedSearch.wrongValue

theorem unbound : sample false "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample = new TA(makeCtorArg([5,7,5]));assert.sameValue(sample.indexOf(5,offset),0);});" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedSearch.unbound

theorem tooLarge : sample false "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample = new TA(makeCtorArg(11));assert.sameValue(sample.indexOf(0),0);});" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedSearch.tooLarge

theorem largeEmpty : sample false "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample = new TA(makeCtorArg(22));assert.sameValue(sample.indexOf(0,22),-1);});" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedSearch.largeEmpty

theorem failure : sample false "testWithTypedArrayConstructors(function(TA,makeCtorArg){const s = new TA(1); assert.sameValue(s.includes(0),true);});" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedSearch.failure

theorem opaqueNeedle : sample false "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg(10));assert.sameValue(sample.includes({valueOf:Test262Error.thrower},-9),false);});" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedSearch.opaqueNeedle
end JsProof.Test262.TypedSearch
