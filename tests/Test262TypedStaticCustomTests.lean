import Test262TypedStaticCustom
import Test262Reflexivity

/-!
A repeated constructor reuses the selected object. Validation rejects a shorter one.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedStaticCustom
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts)
open TypedCallback.Read (binding raises simple same finish nat increment)
open TypedCtorProto.Read (ending)
open TypedCtorBuffer.Read (thrower)
open TypedArrays.Static (Context Input Frame Phase End Ops Runs run)
open TypedArrays.Species (number)
open Assignment.Closing (Hooks)
open Keyed.Constructor (nextKey doneKey valueKey)
open Assign (lengthKey)


open TypedStaticGate (Method)
open TypedArrayStates (Layout targetId target bufferId)
open ByteConversions (Column atIndex)
open DataViews (History Admits Encoding Update)
open TypedArraySetup (Request)

open Iteration.Indexed (Cursor)
open TypedStaticGate (iteratorKey ordinary errorObject intrinsic concrete)
open TypedColumn (normalize image)
open TypedArrays.Static (Compatible)

open TypedArrayIndex (Snapshot region successive)
open TypedArraySetup (factories)
open DataViews (replay recorded)
open TypedStaticValues (State Memory Batch Source)

open TypedStaticStore (slots request record Valid Committed)

set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.TypedStaticCustom.lexAll
#print axioms JsProof.Test262.TypedStaticCustom.parse
#print axioms JsProof.Test262.TypedStaticCustom.verify
#print axioms JsProof.Test262.TypedStaticCustom.lookup
#print axioms JsProof.Test262.TypedStaticCustom.room
#print axioms JsProof.Test262.TypedStaticCustom.completed
#print axioms JsProof.Test262.TypedStaticCustom.short_no_write
#print axioms JsProof.Test262.TypedStaticCustom.kept
#print axioms JsProof.Test262.TypedStaticCustom.reused
#print axioms JsProof.Test262.TypedStaticCustom.mutable
#print axioms JsProof.Test262.TypedStaticCustom.sequence
#print axioms JsProof.Test262.TypedStaticCustom.verified
#print axioms JsProof.Test262.TypedStaticCustom.passBoth
#print axioms JsProof.Test262.TypedStaticStore.sized
#print axioms JsProof.Test262.TypedStaticStore.length
#print axioms JsProof.Test262.TypedStaticStore.present
#print axioms JsProof.Test262.TypedStaticStore.missing
#print axioms JsProof.Test262.TypedStaticStore.selection
#print axioms JsProof.Test262.TypedStaticStore.compatible
#print axioms JsProof.Test262.TypedStaticStore.bytesAfter
#print axioms JsProof.Test262.TypedStaticStore.unchanged
#print axioms JsProof.Test262.TypedStaticStore.separate
#print axioms JsProof.Test262.TypedStaticStore.commit
#print axioms JsProof.Test262.TypedStaticStore.Committed.read
#print axioms JsProof.Test262.TypedStaticStore.Committed.unchanged
#print axioms JsProof.Test262.TypedStaticStore.Committed.admits

def sample (s : String) :=
  match lexAll s with
  | .ok ts => (parse ts).any verify
  | _ => false

theorem unit_custom : sample "var sourceItor=[7,8];var sourceObj={length:2};testWithTypedArrayConstructors(function(TA,makeCtorArg){var result;var custom=new TA(makeCtorArg(3));var ctor=function(){return custom;};result=TypedArray.from.call(ctor,sourceItor);assert.sameValue(result,custom);result=TypedArray.from.call(ctor,sourceObj);assert.sameValue(result,custom,\"longer\");},null,null,[\"immutable\"]);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedStaticCustom.unit_custom

theorem unit_short : sample "testWithTypedArrayConstructors(function(TA,makeCtorArg){var ctor=function(){return new TA(makeCtorArg(1));};assert.throws(TypeError,function(){TypedArray.of.call(ctor,7,8);});});" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedStaticCustom.unit_short

theorem unit_repeat : sample "var sourceItor=[7,8];var sourceObj={length:2};testWithTypedArrayConstructors(function(TA,makeCtorArg){var result;var custom=new TA(makeCtorArg(3));var ctor=function(){return custom;};result=TypedArray.from.call(ctor,sourceItor);assert.sameValue(result,custom);result=TypedArray.from.call(ctor,sourceObj);assert.sameValue(result,custom,\"longer\");custom=new TA(makeCtorArg(2));result=TypedArray.from.call(ctor,sourceItor);assert.sameValue(result,custom);result=TypedArray.from.call(ctor,sourceObj);assert.sameValue(result,custom,\"longer\");},null,null,[\"immutable\"]);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedStaticCustom.unit_repeat

theorem unit_big : sample "testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var result;var custom=new TA(makeCtorArg(3));var ctor=function(){return custom;};result=TypedArray.of.call(ctor,2n,5n,3n);assert.sameValue(result,custom);result=TypedArray.of.call(ctor,6n);assert.sameValue(result,custom);},null,null,[\"immutable\"]);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedStaticCustom.unit_big

theorem unit_fixed : sample "testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var sourceItor=[6n,8n];var sourceObj={0:9n,1:4n,length:2};var result;var custom=new TA(makeCtorArg(3));var ctor=function(){return custom;};result=TypedArray.from.call(ctor,sourceItor);assert.sameValue(result,custom);result=TypedArray.from.call(ctor,sourceObj);assert.sameValue(result,custom,\"longer\");},null,null,[\"immutable\"]);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedStaticCustom.unit_fixed

theorem unit_wrongShort : sample "testWithTypedArrayConstructors(function(TA,makeCtorArg){var ctor=function(){return new TA(makeCtorArg(2));};assert.throws(TypeError,function(){TypedArray.of.call(ctor,7,8);});});" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedStaticCustom.unit_wrongShort

theorem unit_wrongResult : sample "testWithTypedArrayConstructors(function(TA,makeCtorArg){var result;var custom=new TA(makeCtorArg(3));var ctor=function(){return custom;};result=TypedArray.of.call(ctor,5,7,9);assert.sameValue(result,ctor);result=TypedArray.of.call(ctor,3);assert.sameValue(result,custom);},null,null,[\"immutable\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedStaticCustom.unit_wrongResult

theorem unit_truncated : sample "var sourceItor=[7,8];var sourceObj={length:2};testWithTypedArrayConstructors(function(TA,makeCtorArg){var result;var custom=new TA(makeCtorArg(1));var ctor=function(){return custom;};result=TypedArray.from.call(ctor,sourceItor);assert.sameValue(result,custom);result=TypedArray.from.call(ctor,sourceObj);assert.sameValue(result,custom,\"longer\");},null,null,[\"immutable\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedStaticCustom.unit_truncated

theorem unit_unhandled : sample "var sourceItor=[7,8];var sourceObj={length:2};testWithTypedArrayConstructors(function(TA,makeCtorArg){var result;var custom=new TA(makeCtorArg(3));var ctor=function(){return custom;};result=TypedArray.from.call(ctor,sourceItor);assert.sameValue(result,custom);result=TypedArray.from.call(ctor,sourceObj);assert.sameValue(result,custom,\"longer\");});" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedStaticCustom.unit_unhandled

theorem unit_line : sample "var sourceItor=[7,8];var sourceObj={length:2};testWithTypedArrayConstructors(function(TA,makeCtorArg){var result;var custom=new TA(makeCtorArg(3));var ctor=function(){return\ncustom;};result=TypedArray.from.call(ctor,sourceItor);assert.sameValue(result,custom);result=TypedArray.from.call(ctor,sourceObj);assert.sameValue(result,custom,\"longer\");},null,null,[\"immutable\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedStaticCustom.unit_line

theorem unit_wrongType : sample "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sourceItor=[6n,8n];var sourceObj={0:9n,1:4n,length:2};var result;var custom=new TA(makeCtorArg(3));var ctor=function(){return custom;};result=TypedArray.from.call(ctor,sourceItor);assert.sameValue(result,custom);result=TypedArray.from.call(ctor,sourceObj);assert.sameValue(result,custom,\"longer\");},null,null,[\"immutable\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedStaticCustom.unit_wrongType

theorem unit_overwrite : sample "var sourceItor=[7,8];var sourceObj={length:2};testWithTypedArrayConstructors(function(TA,makeCtorArg){var custom;var custom=new TA(makeCtorArg(3));var ctor=function(){return custom;};result=TypedArray.from.call(ctor,sourceItor);assert.sameValue(result,custom);result=TypedArray.from.call(ctor,sourceObj);assert.sameValue(result,custom,\"longer\");},null,null,[\"immutable\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedStaticCustom.unit_overwrite

theorem unit_close : sample "testWithTypedArrayConstructors(function(TA,makeCtorArg){var ctor=function(){return new TA(makeCtorArg(1));};assert.throws(TypeError,function(){TypedArray.of.call(ctor,7,8));});});" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedStaticCustom.unit_close
end JsProof.Test262.TypedStaticCustom
