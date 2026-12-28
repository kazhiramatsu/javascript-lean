import Test262TypedSetTables
import Test262Reflexivity

/-!
Shared blocks, equal and mixed kinds, overlap and rejection controls.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSetTables
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArraySetup (factories)
open TypedArrayStates (Layout targetId target bufferId)
open ByteConversions (Column atIndex)
open DataViews (History Admits Update Encoding replay)
open TypedArrayIndex (Snapshot region successive)
open TypedColumn (Writes Normalized normalize lane)
open TypedStaticStore (record Valid)
open TypedArrays.Transfer (Present Runs Copied remote rawOps rawCopy)
open TypedArrays (View Capacity Slots Observe)
open TypedSetGate.Id (typedSrc)
open TypedSetGate (secondary)
open DataViews (Bytes)
open TypedArraySetup (Request)
open KeyedTable.Read (take word text datum Reader)
open TypedCallback (Parts)
open TypedCallback.Read (binding raises simple same finish nat increment)
open Assignments (ascii)
open TypedSetCopy (Pair fresh prefixView merge Contents overlay)
open TypedArrayIndex (Filled exactCell converted)
open TypedArrayResize (format)
open TypedArrays.Transfer (Ops typed_success)
open TypedArrays.Species (big)
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.TypedSetTables.lexAll
#print axioms JsProof.Test262.TypedSetTables.parse
#print axioms JsProof.Test262.TypedSetTables.verify
#print axioms JsProof.Test262.TypedSetTables.active_head
#print axioms JsProof.Test262.TypedSetTables.active_read
#print axioms JsProof.Test262.TypedSetTables.recoded
#print axioms JsProof.Test262.TypedSetTables.stored_after
#print axioms JsProof.Test262.TypedSetTables.stored_before
#print axioms JsProof.Test262.TypedSetTables.untouched
#print axioms JsProof.Test262.TypedSetTables.numeric_step
#print axioms JsProof.Test262.TypedSetTables.transferred
#print axioms JsProof.Test262.TypedSetTables.Transferred.read
#print axioms JsProof.Test262.TypedSetTables.Transferred.other
#print axioms JsProof.Test262.TypedSetTables.Transferred.source
#print axioms JsProof.Test262.TypedSetTables.Transferred.fetch
#print axioms JsProof.Test262.TypedSetTables.selected
#print axioms JsProof.Test262.TypedSetTables.equal_record
#print axioms JsProof.Test262.TypedSetTables.initialized
#print axioms JsProof.Test262.TypedSetTables.acquire
#print axioms JsProof.Test262.TypedSetTables.take_cells
#print axioms JsProof.Test262.TypedSetTables.paired
#print axioms JsProof.Test262.TypedSetTables.completed
#print axioms JsProof.Test262.TypedSetTables.Roster.supported
#print axioms JsProof.Test262.TypedSetTables.successful
#print axioms JsProof.Test262.TypedSetTables.completedAll
#print axioms JsProof.Test262.TypedSetTables.verified
#print axioms JsProof.Test262.TypedSetTables.passBoth

def probe (s : String) :=
  match lexAll s with
  | .ok ts => (parse ts).any verify
  | _ => false

theorem aliasing : probe "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample,src,result;sample=new TA(makeCtorArg([4,8,3]));src=new TA(sample.buffer,0,2);result=sample.set(src,1);assert(compareArray(sample,[4,4,8]), 'after '+sample);assert.sameValue(result,undefined,'value');},null,null,[\"immutable\"]);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedSetTables.aliasing

theorem reencoded : probe "testWithTypedArrayConstructors(function(TA,makeCtorArg){var other=TA===Float32Array?Float64Array:Float32Array;var src=new other([11,12]);var sample,result;sample=new TA(makeCtorArg([4,8,3]));result=sample.set(src,1);assert(compareArray(sample,[4,11,12]), 'after '+sample);assert.sameValue(result,undefined,'value');},null,null,[\"immutable\"]);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedSetTables.reencoded

theorem equal : probe "testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var sample,result;var src=new TA(makeCtorArg([11n,12n]));sample=new TA(makeCtorArg([4n,8n,3n]));result=sample.set(src,1);assert(compareArray(sample,[4n,11n,12n]), 'after '+sample);assert.sameValue(result,undefined,'value');},null,null,[\"immutable\"]);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedSetTables.equal

theorem shared : probe "testWithBigIntTypedArrayConstructors(function(TA){var sample,src,result,sab;sab=new SharedArrayBuffer(3*TA.BYTES_PER_ELEMENT);sample=new TA(sab);sample[0]=4n;sample[1]=8n;sample[2]=3n;src=new TA(sample.buffer,0,2);result=sample.set(src,1);assert(compareArray(sample,[4n,4n,8n]), 'after '+sample);assert.sameValue(result,undefined,'value');},null,[\"passthrough\"]);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedSetTables.shared

theorem integer_group : probe "var int_views=[Int8Array,Uint8Array,Int16Array,Uint16Array,Int32Array,Uint32Array];testWithTypedArrayConstructors(function(TA){var sample,src,result,sab;sab=new SharedArrayBuffer(3*TA.BYTES_PER_ELEMENT);sample=new TA(sab);sample[0]=4;sample[1]=8;sample[2]=3;src=new TA(sample.buffer,0,2);result=sample.set(src,1);assert(compareArray(sample,[4,4,8]), 'after '+sample);assert.sameValue(result,undefined,'value');},int_views);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedSetTables.integer_group

theorem both : probe "testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var sample,result;var sab=new SharedArrayBuffer(1*TA.BYTES_PER_ELEMENT);var src=new TA(sab);src[0]=8n;sample=new TA(makeCtorArg([5n,7n]));result=sample.set(src,1);assert(compareArray(sample,[5n,8n]), 'after '+sample);assert.sameValue(result,undefined,'value');src=new TA(makeCtorArg([8n]));sab=new SharedArrayBuffer(2*TA.BYTES_PER_ELEMENT);sample=new TA(sab);sample[0]=5n;sample[1]=7n;result=sample.set(src,0);assert(compareArray(sample,[8n,7n]), 'after '+sample);assert.sameValue(result,undefined,'value');var sab1=new SharedArrayBuffer(1*TA.BYTES_PER_ELEMENT);src=new TA(sab1);src[0]=8n;var sab2;sab2=new SharedArrayBuffer(2*TA.BYTES_PER_ELEMENT);sample=new TA(sab2);sample[0]=5n;sample[1]=7n;result=sample.set(src,1);assert(compareArray(sample,[5n,8n]), 'after '+sample);assert.sameValue(result,undefined,'value');},null,null,[\"immutable\"]);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedSetTables.both

theorem mixed : probe "var int_views=[Int8Array,Uint8Array,Int16Array,Uint16Array,Int32Array,Uint32Array];testWithTypedArrayConstructors(function(TA,makeCtorArg){var other=Int32Array;var sab=new SharedArrayBuffer(1*other.BYTES_PER_ELEMENT);var src=new other(sab);src[0]=8;var sample,result;sample=new TA(makeCtorArg([5,7]));result=sample.set(src,1);assert(compareArray(sample,[5,8]), 'after '+sample);assert.sameValue(result,undefined,'value');src=new other([8]);sab=new SharedArrayBuffer(2*TA.BYTES_PER_ELEMENT);sample=new TA(sab);sample[0]=5;sample[1]=7;result=sample.set(src,0);assert(compareArray(sample,[8,7]), 'after '+sample);assert.sameValue(result,undefined,'value');var sab1=new SharedArrayBuffer(1*other.BYTES_PER_ELEMENT);src=new other(sab1);src[0]=8;var sab2;sab2=new SharedArrayBuffer(2*TA.BYTES_PER_ELEMENT);sample=new TA(sab2);sample[0]=5;sample[1]=7;result=sample.set(src,1);assert(compareArray(sample,[5,8]), 'after '+sample);assert.sameValue(result,undefined,'value');},int_views,null,[\"immutable\"]);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedSetTables.mixed

theorem mixed_big : probe "testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var sab=new SharedArrayBuffer(1*BigInt64Array.BYTES_PER_ELEMENT);var otherCtor=TA===BigInt64Array?BigUint64Array:BigInt64Array;var src=new otherCtor(sab);src[0]=8n;var sample,result;sample=new TA(makeCtorArg([5n,7n]));result=sample.set(src,1);assert(compareArray(sample,[5n,8n]), 'after '+sample);assert.sameValue(result,undefined,'value');src=new BigInt64Array([8n]);sab=new SharedArrayBuffer(2*TA.BYTES_PER_ELEMENT);sample=new TA(sab);sample[0]=5n;sample[1]=7n;result=sample.set(src,0);assert(compareArray(sample,[8n,7n]), 'after '+sample);assert.sameValue(result,undefined,'value');var sab1=new SharedArrayBuffer(1*BigInt64Array.BYTES_PER_ELEMENT);src=new BigInt64Array(sab1);src[0]=8n;var sab2;sab2=new SharedArrayBuffer(2*TA.BYTES_PER_ELEMENT);sample=new TA(sab2);sample[0]=5n;sample[1]=7n;result=sample.set(src,1);assert(compareArray(sample,[5n,8n]), 'after '+sample);assert.sameValue(result,undefined,'value');},null,null,[\"immutable\"]);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedSetTables.mixed_big

theorem blind_forward : probe "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample,src,result;sample=new TA(makeCtorArg([4,8,3]));src=new TA(sample.buffer,0,2);result=sample.set(src,1);assert(compareArray(sample,[4,4,4]), 'after '+sample);assert.sameValue(result,undefined,'value');},null,null,[\"immutable\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedSetTables.blind_forward

theorem out_of_bounds : probe "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample,src,result;sample=new TA(makeCtorArg([4,8,3]));src=new TA(sample.buffer,0,5);result=sample.set(src,1);assert(compareArray(sample,[4,4,8]), 'after '+sample);assert.sameValue(result,undefined,'value');},null,null,[\"immutable\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedSetTables.out_of_bounds

theorem wrong_type : probe "testWithTypedArrayConstructors(function(TA,makeCtorArg){var other=TA===Float32Array?BigInt64Array:Float32Array;var src=new other([11,12]);var sample,result;sample=new TA(makeCtorArg([4,8,3]));result=sample.set(src,1);assert(compareArray(sample,[4,11,12]), 'after '+sample);assert.sameValue(result,undefined,'value');},null,null,[\"immutable\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedSetTables.wrong_type

theorem too_long : probe "testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var sample,result;var src=new TA(makeCtorArg([11n,12n]));sample=new TA(makeCtorArg([4n,8n,3n]));result=sample.set(src,2);assert(compareArray(sample,[4n,11n,12n]), 'after '+sample);assert.sameValue(result,undefined,'value');},null,null,[\"immutable\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedSetTables.too_long

theorem wrong_selection : probe "testWithBigIntTypedArrayConstructors(function(TA){var sample,src,result,sab;sab=new SharedArrayBuffer(3*TA.BYTES_PER_ELEMENT);sample=new TA(sab);sample[0]=4n;sample[1]=8n;sample[2]=3n;src=new TA(sample.buffer,0,2);result=sample.set(src,1);assert(compareArray(sample,[4n,4n,8n]), 'after '+sample);assert.sameValue(result,undefined,'value');},null,[\"immutable\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedSetTables.wrong_selection

theorem wrong_width : probe "testWithBigIntTypedArrayConstructors(function(TA){var sample,src,result,sab;sab=new SharedArrayBuffer(2*TA.BYTES_PER_ELEMENT);sample=new TA(sab);sample[0]=4n;sample[1]=8n;sample[2]=3n;src=new TA(sample.buffer,0,2);result=sample.set(src,1);assert(compareArray(sample,[4n,4n,8n]), 'after '+sample);assert.sameValue(result,undefined,'value');},null,[\"passthrough\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedSetTables.wrong_width

theorem missing_data : probe "var int_views=[Int8Array,Uint8Array,Int16Array,Uint16Array,Int32Array,Uint32Array];testWithTypedArrayConstructors(function(TA){var sample,src,result,sab;sab=new SharedArrayBuffer(3*TA.BYTES_PER_ELEMENT);sample=new TA(sab);sample[1]=8;sample[2]=3;src=new TA(sample.buffer,0,2);result=sample.set(src,1);assert(compareArray(sample,[4,4,8]), 'after '+sample);assert.sameValue(result,undefined,'value');},int_views);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedSetTables.missing_data

theorem extra_argument : probe "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample,src,result;sample=new TA(makeCtorArg([4,8,3]));src=new TA(sample.buffer,0,2,4);result=sample.set(src,1);assert(compareArray(sample,[4,4,8]), 'after '+sample);assert.sameValue(result,undefined,'value');},null,null,[\"immutable\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedSetTables.extra_argument

theorem unaligned : probe "testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var sample,result;var sab=new SharedArrayBuffer(1*BigInt64Array.BYTES_PER_ELEMENT);var src=new TA(sab);src[0]=8n;sample=new TA(makeCtorArg([5n,7n]));result=sample.set(src,1);assert(compareArray(sample,[5n,8n]), 'after '+sample);assert.sameValue(result,undefined,'value');src=new TA(makeCtorArg([8n]));sab=new SharedArrayBuffer(2*TA.BYTES_PER_ELEMENT);sample=new TA(sab);sample[0]=5n;sample[1]=7n;result=sample.set(src,0);assert(compareArray(sample,[8n,7n]), 'after '+sample);assert.sameValue(result,undefined,'value');var sab1=new SharedArrayBuffer(1*TA.BYTES_PER_ELEMENT);src=new TA(sab1);src[0]=8n;var sab2;sab2=new SharedArrayBuffer(2*TA.BYTES_PER_ELEMENT);sample=new TA(sab2);sample[0]=5n;sample[1]=7n;result=sample.set(src,1);assert(compareArray(sample,[5n,8n]), 'after '+sample);assert.sameValue(result,undefined,'value');},null,null,[\"immutable\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedSetTables.unaligned
end JsProof.Test262.TypedSetTables
