import Test262TypedSetSlots
import Test262Reflexivity

/-!
Ordered checks, preserved state on failure and parser controls.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSetSlots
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
open TypedSetTables (recode writeOne active)
open TypedSetStore (State Hooks Edits Concrete Representative)
open TypedArrays.Transfer (raw_step)
open TypedArrayFamily (parentNode holderNode)
open Properties (Applied Fields)
open TypedCallbackLength (ownBase)

set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.TypedSetSlots.lexAll
#print axioms JsProof.Test262.TypedSetSlots.parse
#print axioms JsProof.Test262.TypedSetSlots.verify
#print axioms JsProof.Test262.TypedSetSlots.decoded
#print axioms JsProof.Test262.TypedSetSlots.Decoded.primitive
#print axioms JsProof.Test262.TypedSetSlots.encodable
#print axioms JsProof.Test262.TypedSetSlots.total_copy
#print axioms JsProof.Test262.TypedSetSlots.silent
#print axioms JsProof.Test262.TypedSetSlots.installation
#print axioms JsProof.Test262.TypedSetSlots.other_big
#print axioms JsProof.Test262.TypedSetSlots.alias_pair
#print axioms JsProof.Test262.TypedSetSlots.copied_values
#print axioms JsProof.Test262.TypedSetSlots.external
#print axioms JsProof.Test262.TypedSetSlots.typed
#print axioms JsProof.Test262.TypedSetSlots.ordinary
#print axioms JsProof.Test262.TypedSetSlots.visit
#print axioms JsProof.Test262.TypedSetSlots.verified
#print axioms JsProof.Test262.TypedSetSlots.passBoth

def probe (s : String) :=
  match lexAll s with
  | .ok ts => (parse ts).any verify
  | _ => false

theorem overlay : probe "var getCalls=0;var desc={get:function getLen(){getCalls++;return 6;}};Object.defineProperty(TypedArray.prototype,\"byteOffset\",desc);testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg(2));var src=new TA(makeCtorArg([4,5]));var differentTA=TA===Uint8Array?Int8Array:Uint8Array;var src2=new differentTA(makeCtorArg([4,5]));var src3=new differentTA(sample.buffer,0,2);Object.defineProperty(TA.prototype,\"byteOffset\",desc);Object.defineProperty(src,\"byteOffset\",desc);Object.defineProperty(src2,\"byteOffset\",desc);Object.defineProperty(src3,\"byteOffset\",desc);sample.set(src);sample.set(src2);sample.set(src3);assert.sameValue(getCalls,0);},null,[\"passthrough\"]);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedSetSlots.overlay

theorem mutable_views : probe "var getCalls=0;var desc={get:function(){getCalls++;return 6;}};Object.defineProperty(TypedArray.prototype,\"byteOffset\",desc);testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg(2));var src=new TA(makeCtorArg([2n,3n]));var other=TA===BigInt64Array?BigUint64Array:BigInt64Array;var src2=new other([2n,3n]);var src3=new other(sample.buffer,0,2);Object.defineProperty(TA.prototype,\"byteOffset\",desc);Object.defineProperty(sample,\"byteOffset\",desc);sample.set(src);sample.set(src2);sample.set(src3);assert.sameValue(getCalls,0);},null,null,[\"immutable\"]);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedSetSlots.mutable_views

theorem typed_receiver : probe "var getCalls=0;var desc={get:function(){getCalls++;return 6;}};Object.defineProperty(TypedArray.prototype,\"length\",desc);testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg(2));var src=new TA(makeCtorArg([2n,3n]));Object.defineProperty(TA.prototype,\"length\",desc);Object.defineProperty(sample,\"length\",desc);sample.set(src);assert.sameValue(getCalls,0);},null,[\"passthrough\"]);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedSetSlots.typed_receiver

theorem typed_source : probe "var getCalls=0;var desc={get:function getLen(){getCalls++;return 6;}};Object.defineProperty(TypedArray.prototype,\"length\",desc);testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg(2));var src=new TA(makeCtorArg([4,5]));Object.defineProperty(TA.prototype,\"length\",desc);Object.defineProperty(src,\"length\",desc);sample.set(src);assert.sameValue(getCalls,0);},null,[\"passthrough\"]);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedSetSlots.typed_source

theorem array : probe "var getCalls=0;var desc={get:function(){getCalls++;return 6;}};Object.defineProperty(TypedArray.prototype,\"length\",desc);testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg(2));Object.defineProperty(TA.prototype,\"length\",desc);Object.defineProperty(sample,\"length\",desc);sample.set([4,5]);assert.sameValue(getCalls,0);},null,[\"passthrough\"]);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedSetSlots.array

theorem big_array : probe "var getCalls=0;var desc={get:function(){getCalls++;return 6;}};Object.defineProperty(TypedArray.prototype,\"length\",desc);testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg(2));Object.defineProperty(TA.prototype,\"length\",desc);Object.defineProperty(sample,\"length\",desc);sample.set([2n,3n]);assert.sameValue(getCalls,0);},null,[\"passthrough\"]);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedSetSlots.big_array

theorem getter_read : probe "var getCalls=0;var desc={get:function(){getCalls++;return 6;}};Object.defineProperty(TypedArray.prototype,\"length\",desc);testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg(2));var src=new TA(makeCtorArg([4,5]));Object.defineProperty(TA.prototype,\"length\",desc);Object.defineProperty(sample,\"length\",desc);sample.set(src);assert.sameValue(getCalls,1);},null,[\"passthrough\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedSetSlots.getter_read

theorem helper_reads : probe "var getCalls=0;var desc={get:function(){getCalls++;return 6;}};Object.defineProperty(TypedArray.prototype,\"length\",desc);testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg(2));var src=new TA(makeCtorArg([4,5]));Object.defineProperty(TA.prototype,\"length\",desc);Object.defineProperty(sample,\"length\",desc);sample.set(src);assert.sameValue(getCalls,0);},null,null,[\"immutable\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedSetSlots.helper_reads

theorem different_layout : probe "var getCalls=0;var desc={get:function getLen(){getCalls++;return 6;}};Object.defineProperty(TypedArray.prototype,\"byteOffset\",desc);testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg(2));var src=new TA(makeCtorArg([4,5]));var differentTA=TA===Uint8Array?Int8Array:Uint8Array;var src2=new differentTA(makeCtorArg([4,5]));var src3=new differentTA(sample.buffer,1,2);Object.defineProperty(TA.prototype,\"byteOffset\",desc);Object.defineProperty(src,\"byteOffset\",desc);Object.defineProperty(src2,\"byteOffset\",desc);Object.defineProperty(src3,\"byteOffset\",desc);sample.set(src);sample.set(src2);sample.set(src3);assert.sameValue(getCalls,0);},null,[\"passthrough\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedSetSlots.different_layout

theorem not_strict : probe "var getCalls=0;var desc={get:function getLen(){getCalls++;return 6;}};Object.defineProperty(TypedArray.prototype,\"byteOffset\",desc);testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg(2));var src=new TA(makeCtorArg([4,5]));var differentTA=TA==Uint8Array?Int8Array:Uint8Array;var src2=new differentTA(makeCtorArg([4,5]));var src3=new differentTA(sample.buffer,0,2);Object.defineProperty(TA.prototype,\"byteOffset\",desc);Object.defineProperty(src,\"byteOffset\",desc);Object.defineProperty(src2,\"byteOffset\",desc);Object.defineProperty(src3,\"byteOffset\",desc);sample.set(src);sample.set(src2);sample.set(src3);assert.sameValue(getCalls,0);},null,[\"passthrough\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedSetSlots.not_strict

theorem missing_alias : probe "var getCalls=0;var desc={get:function getLen(){getCalls++;return 6;}};Object.defineProperty(TypedArray.prototype,\"byteOffset\",desc);testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg(2));var src=new TA(makeCtorArg([4,5]));var differentTA=TA===Uint8Array?Int8Array:Uint8Array;var src2=new differentTA(makeCtorArg([4,5]));var src3=new differentTA(sample.buffer,0,2);Object.defineProperty(TA.prototype,\"byteOffset\",desc);Object.defineProperty(src,\"byteOffset\",desc);Object.defineProperty(src2,\"byteOffset\",desc);Object.defineProperty(src3,\"byteOffset\",desc);sample.set(src);sample.set(src2);assert.sameValue(getCalls,0);},null,[\"passthrough\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedSetSlots.missing_alias

theorem intervening_read : probe "var getCalls=0;var desc={get:function(){getCalls++;return 6;}};Object.defineProperty(TypedArray.prototype,\"length\",desc);testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg(2));var src=new TA(makeCtorArg([4,5]));Object.defineProperty(TA.prototype,\"length\",desc);Object.defineProperty(sample,\"length\",desc);sample.length;sample.set(src);assert.sameValue(getCalls,0);},null,[\"passthrough\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedSetSlots.intervening_read

theorem extra_input : probe "var getCalls=0;var desc={get:function(){getCalls++;return 6;}};Object.defineProperty(TypedArray.prototype,\"length\",desc);testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg(2));var src=new TA(makeCtorArg([4,5,0]));Object.defineProperty(TA.prototype,\"length\",desc);Object.defineProperty(sample,\"length\",desc);sample.set(src);assert.sameValue(getCalls,0);},null,[\"passthrough\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedSetSlots.extra_input

theorem invisible_effect : probe "var getCalls=0;var desc={get:function(){getCalls\n++;return 6;}};Object.defineProperty(TypedArray.prototype,\"length\",desc);testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg(2));var src=new TA(makeCtorArg([4,5]));Object.defineProperty(TA.prototype,\"length\",desc);Object.defineProperty(sample,\"length\",desc);sample.set(src);assert.sameValue(getCalls,0);},null,[\"passthrough\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedSetSlots.invisible_effect

theorem hidden_return : probe "var getCalls=0;var desc={get:function(){getCalls++;return\n6;}};Object.defineProperty(TypedArray.prototype,\"length\",desc);testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg(2));var src=new TA(makeCtorArg([4,5]));Object.defineProperty(TA.prototype,\"length\",desc);Object.defineProperty(sample,\"length\",desc);sample.set(src);assert.sameValue(getCalls,0);},null,[\"passthrough\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedSetSlots.hidden_return
end JsProof.Test262.TypedSetSlots
