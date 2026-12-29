import Test262TypedGetter
import Test262Reflexivity

/-!
Ordered checks, preserved state on failure and parser controls.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedGetter
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness Capacity)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArraySetup (Request Built Selection factories tracks)
open TypedArrayStates (Layout target targetId bufferId)
open TypedArrayInstances (Getter)
open TypedArrayBrands (enter number string)
open KeyedTable.Read (take word datum text Reader)
open TypedCallback (Parts)
open TypedCallback.Read (binding family raises same finish nat)
open Assignments (ascii)

set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096


#print axioms JsProof.Test262.TypedGetter.lexAll
#print axioms JsProof.Test262.TypedGetter.parse
#print axioms JsProof.Test262.TypedGetter.verify
#print axioms JsProof.Test262.TypedGetter.read_live
#print axioms JsProof.Test262.TypedGetter.named
#print axioms JsProof.Test262.TypedGetter.width
#print axioms JsProof.Test262.TypedGetter.small
#print axioms JsProof.Test262.TypedGetter.exact_width
#print axioms JsProof.Test262.TypedGetter.direct
#print axioms JsProof.Test262.TypedGetter.via
#print axioms JsProof.Test262.TypedGetter.region
#print axioms JsProof.Test262.TypedGetter.bufferView
#print axioms JsProof.Test262.TypedGetter.copied
#print axioms JsProof.Test262.TypedGetter.located
#print axioms JsProof.Test262.TypedGetter.rejected
#print axioms JsProof.Test262.TypedGetter.four
#print axioms JsProof.Test262.TypedGetter.inherited
#print axioms JsProof.Test262.TypedGetter.ran
#print axioms JsProof.Test262.TypedGetter.helper_eq
#print axioms JsProof.Test262.TypedGetter.verified
#print axioms JsProof.Test262.TypedGetter.passBoth

def probeScript (s : String) :=
  match lexAll s with
  | .ok ts => (parse ts).any verify
  | _ => false

theorem size_bytes : probeScript "testWithTypedArrayConstructors(function(TA,makeCtorArg){var bytesPerElement=TA.BYTES_PER_ELEMENT;var ta1=new TA();assert.sameValue(ta1.byteLength,0);var ta2=new TA(makeCtorArg(6));assert.sameValue(ta2.byteLength,6*bytesPerElement);});" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedGetter.size_bytes

theorem size_count : probeScript "testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var ta1=new TA();assert.sameValue(ta1.length,0);var ta2=new TA(makeCtorArg(12));assert.sameValue(ta2.length,12);});" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedGetter.size_count

theorem name_tag : probeScript "testWithTypedArrayConstructors(function(TA,makeCtorArg){var ta=new TA(makeCtorArg(1));assert.sameValue(ta[Symbol.toStringTag],TA.name);});" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedGetter.name_tag

theorem buffer_identity : probeScript "testWithTypedArrayConstructors(function(TA,makeCtorArg){var buffer=makeCtorArg(6);var ta=new TA(buffer);assert.sameValue(ta.buffer,buffer);},null,['arraybuffer']);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedGetter.buffer_identity

theorem boundary_offset : probeScript "testWithTypedArrayConstructors(function(TA,makeCtorArg){var ta1=new TA();assert.sameValue(ta1.byteOffset,0);var offset=2*TA.BYTES_PER_ELEMENT;var buffer1=makeCtorArg(2);var ta2=new TA(buffer1,offset);assert.sameValue(ta2.byteOffset,offset);var buffer2=makeCtorArg(9);var sample=new TA(buffer2,offset);var ta3=new TA(sample);assert.sameValue(ta3.byteOffset,0);},null,['arraybuffer']);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedGetter.boundary_offset

theorem reject_four : probeScript "var TypedArrayPrototype=TypedArray.prototype;var getter=Object.getOwnPropertyDescriptor(TypedArrayPrototype,'length').get;assert.throws(TypeError,function(){getter.call({});},'probe');assert.throws(TypeError,function(){getter.call([]);},'probe');var ab=new ArrayBuffer(8);assert.throws(TypeError,function(){getter.call(ab);},'probe');var dv=new DataView(new ArrayBuffer(8),0);assert.throws(TypeError,function(){getter.call(dv);},'probe');" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedGetter.reject_four

theorem inherits_object : probeScript "var TypedArrayPrototype=TypedArray.prototype;var getter=Object.getOwnPropertyDescriptor(TypedArrayPrototype,'buffer').get;testWithTypedArrayConstructors((TA,makeCtorArg)=>{var typedArray=new TA(makeCtorArg(3));var o={};Object.setPrototypeOf(o,typedArray);assert.throws(TypeError,function(){getter.call(o);},'probe');});" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedGetter.inherits_object

theorem reject_omitted_width : probeScript "testWithTypedArrayConstructors(function(TA,makeCtorArg){var bytesPerElement=TA.BYTES_PER_ELEMENT;var ta1=new TA();assert.sameValue(ta1.byteLength,0);var ta2=new TA(makeCtorArg(6));assert.sameValue(ta2.byteLength,6);});" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedGetter.reject_omitted_width

theorem reject_count : probeScript "testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var ta1=new TA();assert.sameValue(ta1.length,0);var ta2=new TA(makeCtorArg(12));assert.sameValue(ta2.length,1);});" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedGetter.reject_count

theorem reject_original_offset : probeScript "testWithTypedArrayConstructors(function(TA,makeCtorArg){var ta1=new TA();assert.sameValue(ta1.byteOffset,0);var offset=2*TA.BYTES_PER_ELEMENT;var buffer1=makeCtorArg(2);var ta2=new TA(buffer1,offset);assert.sameValue(ta2.byteOffset,offset);var buffer2=makeCtorArg(9);var sample=new TA(buffer2,offset);var ta3=new TA(sample);assert.sameValue(ta3.byteOffset,2);},null,['arraybuffer']);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedGetter.reject_original_offset

theorem reject_large_offset : probeScript "testWithTypedArrayConstructors(function(TA,makeCtorArg){var ta1=new TA();assert.sameValue(ta1.byteOffset,0);var offset=3*TA.BYTES_PER_ELEMENT;var buffer1=makeCtorArg(2);var ta2=new TA(buffer1,offset);assert.sameValue(ta2.byteOffset,offset);var buffer2=makeCtorArg(9);var sample=new TA(buffer2,offset);var ta3=new TA(sample);assert.sameValue(ta3.byteOffset,0);},null,['arraybuffer']);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedGetter.reject_large_offset

theorem reject_missing_filter : probeScript "testWithTypedArrayConstructors(function(TA,makeCtorArg){var buffer=makeCtorArg(6);var ta=new TA(buffer);assert.sameValue(ta.buffer,buffer);});" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedGetter.reject_missing_filter

theorem reject_tag_type_error : probeScript "var TypedArrayPrototype=TypedArray.prototype;var getter=Object.getOwnPropertyDescriptor(TypedArrayPrototype,'toStringTag').get;assert.throws(TypeError,function(){getter.call({});},'probe');assert.throws(TypeError,function(){getter.call([]);},'probe');var ab=new ArrayBuffer(8);assert.throws(TypeError,function(){getter.call(ab);},'probe');var dv=new DataView(new ArrayBuffer(8),0);assert.throws(TypeError,function(){getter.call(dv);},'probe');" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedGetter.reject_tag_type_error

theorem reject_receiver : probeScript "var TypedArrayPrototype=TypedArray.prototype;var getter=Object.getOwnPropertyDescriptor(TypedArrayPrototype,'buffer').get;testWithTypedArrayConstructors((TA,makeCtorArg)=>{var typedArray=new TA(makeCtorArg(3));var o={};Object.setPrototypeOf(o,typedArray);assert.throws(TypeError,function(){getter.call(typedArray);},'probe');});" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedGetter.reject_receiver

theorem reject_line_break : probeScript "var TypedArrayPrototype=TypedArray.prototype;var getter=Object.getOwnPropertyDescriptor(TypedArrayPrototype,'buffer').get;testWithTypedArrayConstructors((TA,makeCtorArg)/*\n*/=>{var typedArray=new TA(makeCtorArg(3));var o={};Object.setPrototypeOf(o,typedArray);assert.throws(TypeError,function(){getter.call(o);},'probe');});" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedGetter.reject_line_break
end JsProof.Test262.TypedGetter
