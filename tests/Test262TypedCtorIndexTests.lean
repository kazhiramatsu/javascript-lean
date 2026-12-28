import Test262TypedCtorIndex
import Test262Reflexivity

/-!
Dense table traversal, ToIndex, conversion order, whole script and expected failure controls.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedCtorIndex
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

open TypedArrays.Region (Fault Constructed)
open DataViews (Error)
open TypedCtorNew (Size)

set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.TypedCtorIndex.lexAll
#print axioms JsProof.Test262.TypedCtorIndex.parse
#print axioms JsProof.Test262.TypedCtorIndex.verify
#print axioms JsProof.Test262.TypedCtorIndex.fields
#print axioms JsProof.Test262.TypedCtorIndex.Hooks.called
#print axioms JsProof.Test262.TypedCtorIndex.numeric_iff
#print axioms JsProof.Test262.TypedCtorIndex.valid_iff
#print axioms JsProof.Test262.TypedCtorIndex.created
#print axioms JsProof.Test262.TypedCtorIndex.explicit_count
#print axioms JsProof.Test262.TypedCtorIndex.offset_count
#print axioms JsProof.Test262.TypedCtorIndex.observed
#print axioms JsProof.Test262.TypedCtorIndex.extra_iff
#print axioms JsProof.Test262.TypedCtorIndex.executed
#print axioms JsProof.Test262.TypedCtorIndex.verified
#print axioms JsProof.Test262.TypedCtorIndex.passBoth
#print axioms JsProof.Objects.ArrayCallback.Dense.Table.length
#print axioms JsProof.Objects.ArrayCallback.Dense.Table.refs_slot
#print axioms JsProof.Objects.ArrayCallback.Dense.Table.rows_all
#print axioms JsProof.Objects.ArrayCallback.Dense.Table.from_all
#print axioms JsProof.Objects.ArrayCallback.Dense.Table.row_at
#print axioms JsProof.Objects.ArrayCallback.Dense.Table.entry
#print axioms JsProof.Objects.ArrayCallback.Dense.Table.visits

def sample (s : String) :=
  match lexAll s with
  | .ok ts => (parse ts).any verify
  | _ => false

theorem widthBranch : sample "var buffer=new SharedArrayBuffer(32);var obj1={valueOf:function(){return 8;}};var obj2={toString:function(){return 0;}};var items=[[obj1,8,'one'],[obj2,0,'two'],['16',16,'txt'],[-0.999,0,'min']];testWithTypedArrayConstructors(function(TA){items.forEach(function(item){var offset=item[0];var expected=item[1];var name=item[2];var typedArray=new TA(buffer,offset);assert.sameValue(typedArray.byteOffset,expected,name+' x');assert.sameValue(typedArray.constructor,TA,name+' c');assert.sameValue(Object.getPrototypeOf(typedArray),TA.prototype,name+' p');});if(TA.BYTES_PER_ELEMENT===1){var typedArray=new TA(buffer,true);assert.sameValue(typedArray.byteOffset,1);assert.sameValue(typedArray.constructor,TA);assert.sameValue(Object.getPrototypeOf(typedArray),TA.prototype);}else{assert.throws(RangeError,function(){new TA(buffer,true);},'bad');}},null,['passthrough']);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedCtorIndex.widthBranch

theorem inherited : sample "var buffer=new SharedArrayBuffer(32);var obj1={valueOf:function(){return 8;}};var obj2={toString:function(){return 0;}};var items=[[obj2,0,'fallback'],[true,1,'bool'],[2.99,2,'truncate']];testWithBigIntTypedArrayConstructors(function(TA){items.forEach(function(item){var len=item[0];var expected=item[1];var name=item[2];var typedArray=new TA(buffer,0,len);assert.sameValue(typedArray.length,expected,name+' x');assert.sameValue(typedArray.constructor,TA,name+' c');assert.sameValue(Object.getPrototypeOf(typedArray),TA.prototype,name+' p');});},null,['passthrough']);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedCtorIndex.inherited

theorem lengthPrimitive : sample "var items=[[-0,0,'minus'],[null,0,'empty'],[1.08,1,'plus'],[NaN,0,'NaN'],['3',3,'three'],[undefined,0,'missing']];testWithTypedArrayConstructors(function(TA){items.forEach(function(item){var len=item[0];var expected=item[1];var name=item[2];var typedArray=new TA(len);assert.sameValue(typedArray.length,expected,name+' x');assert.sameValue(typedArray.constructor,TA,name+' c');assert.sameValue(Object.getPrototypeOf(typedArray),TA.prototype,name+' p');});},null,['passthrough']);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedCtorIndex.lengthPrimitive

theorem badFallback : sample "var buffer=new SharedArrayBuffer(32);var obj1={valueOf:function(){return 8;}};var obj2={toString:function(){return 0;}};var items=[[obj2,1,'fallback'],[true,1,'bool'],[2.99,2,'truncate']];testWithBigIntTypedArrayConstructors(function(TA){items.forEach(function(item){var len=item[0];var expected=item[1];var name=item[2];var typedArray=new TA(buffer,0,len);assert.sameValue(typedArray.length,expected,name+' x');assert.sameValue(typedArray.constructor,TA,name+' c');assert.sameValue(Object.getPrototypeOf(typedArray),TA.prototype,name+' p');});},null,['passthrough']);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedCtorIndex.badFallback

theorem badThreshold : sample "var buffer=new SharedArrayBuffer(32);var obj1={valueOf:function(){return 8;}};var obj2={toString:function(){return 0;}};var items=[[obj1,8,'one'],[obj2,0,'two'],['16',16,'txt'],[-0.999,0,'min']];testWithTypedArrayConstructors(function(TA){items.forEach(function(item){var offset=item[0];var expected=item[1];var name=item[2];var typedArray=new TA(buffer,offset);assert.sameValue(typedArray.byteOffset,expected,name+' x');assert.sameValue(typedArray.constructor,TA,name+' c');assert.sameValue(Object.getPrototypeOf(typedArray),TA.prototype,name+' p');});if(TA.BYTES_PER_ELEMENT===2){var typedArray=new TA(buffer,true);assert.sameValue(typedArray.byteOffset,1);assert.sameValue(typedArray.constructor,TA);assert.sameValue(Object.getPrototypeOf(typedArray),TA.prototype);}else{assert.throws(RangeError,function(){new TA(buffer,true);},'bad');}},null,['passthrough']);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedCtorIndex.badThreshold

theorem oneBadRow : sample "var items=[[-0,0,'minus'],[null,0,'empty'],[1.08,2,'plus'],[NaN,0,'NaN'],['3',3,'three'],[undefined,0,'missing']];testWithTypedArrayConstructors(function(TA){items.forEach(function(item){var len=item[0];var expected=item[1];var name=item[2];var typedArray=new TA(len);assert.sameValue(typedArray.length,expected,name+' x');assert.sameValue(typedArray.constructor,TA,name+' c');assert.sameValue(Object.getPrototypeOf(typedArray),TA.prototype,name+' p');});},null,['passthrough']);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedCtorIndex.oneBadRow

theorem holes : sample "var items=[[-0,0,'minus'],,[null,0,'empty'],[1.08,1,'plus'],[NaN,0,'NaN'],['3',3,'three'],[undefined,0,'missing']];testWithTypedArrayConstructors(function(TA){items.forEach(function(item){var len=item[0];var expected=item[1];var name=item[2];var typedArray=new TA(len);assert.sameValue(typedArray.length,expected,name+' x');assert.sameValue(typedArray.constructor,TA,name+' c');assert.sameValue(Object.getPrototypeOf(typedArray),TA.prototype,name+' p');});},null,['passthrough']);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedCtorIndex.holes

theorem wrongBinding : sample "var buffer=new SharedArrayBuffer(32);var obj1={valueOf:function(){return 8;}};var obj2={toString:function(){return 0;}};var items=[[obj1,8,'one'],[obj2,0,'two'],['16',16,'txt'],[-0.999,0,'min']];testWithTypedArrayConstructors(function(TA){items.forEach(function(item){var offset=item[2];var expected=item[1];var name=item[2];var typedArray=new TA(buffer,offset);assert.sameValue(typedArray.byteOffset,expected,name+' x');assert.sameValue(typedArray.constructor,TA,name+' c');assert.sameValue(Object.getPrototypeOf(typedArray),TA.prototype,name+' p');});if(TA.BYTES_PER_ELEMENT===1){var typedArray=new TA(buffer,true);assert.sameValue(typedArray.byteOffset,1);assert.sameValue(typedArray.constructor,TA);assert.sameValue(Object.getPrototypeOf(typedArray),TA.prototype);}else{assert.throws(RangeError,function(){new TA(buffer,true);},'bad');}},null,['passthrough']);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedCtorIndex.wrongBinding

theorem undefinedCount : sample "var buffer=new SharedArrayBuffer(32);var obj1={valueOf:function(){return 8;}};var obj2={toString:function(){return 0;}};var items=[[undefined,0,'missing']];testWithTypedArrayConstructors(function(TA){items.forEach(function(item){var len=item[0];var expected=item[1];var name=item[2];var typedArray=new TA(buffer,0,len);assert.sameValue(typedArray.length,expected,name+' x');assert.sameValue(typedArray.constructor,TA,name+' c');assert.sameValue(Object.getPrototypeOf(typedArray),TA.prototype,name+' p');});},null,['passthrough']);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedCtorIndex.undefinedCount

theorem elseMissing : sample "var buffer=new SharedArrayBuffer(32);var obj1={valueOf:function(){return 8;}};var obj2={toString:function(){return 0;}};var items=[[obj1,8,'one'],[obj2,0,'two'],['16',16,'txt'],[-0.999,0,'min']];testWithTypedArrayConstructors(function(TA){items.forEach(function(item){var offset=item[0];var expected=item[1];var name=item[2];var typedArray=new TA(buffer,offset);assert.sameValue(typedArray.byteOffset,expected,name+' x');assert.sameValue(typedArray.constructor,TA,name+' c');assert.sameValue(Object.getPrototypeOf(typedArray),TA.prototype,name+' p');});if(TA.BYTES_PER_ELEMENT===1){var typedArray=new TA(buffer,true);assert.sameValue(typedArray.byteOffset,1);assert.sameValue(typedArray.constructor,TA);assert.sameValue(Object.getPrototypeOf(typedArray),TA.prototype);}else{assert.throws(TypeError,function(){new TA(buffer,true);},'bad');}},null,['passthrough']);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedCtorIndex.elseMissing

theorem notASelector : sample "var buffer=new SharedArrayBuffer(32);var obj1={valueOf:function(){return 8;}};var obj2={toString:function(){return 0;}};var items=[[obj1,8,'one'],[obj2,0,'two'],['16',16,'txt'],[-0.999,0,'min']];testWithTypedArrayConstructors(function(TA){items.forEach(function(item){var offset=item[0];var expected=item[1];var name=item[2];var typedArray=new TA(buffer,offset);assert.sameValue(typedArray.byteOffset,expected,name+' x');assert.sameValue(typedArray.constructor,TA,name+' c');assert.sameValue(Object.getPrototypeOf(typedArray),TA.prototype,name+' p');});if(TA.BYTES_PER_ELEMENT==1){var typedArray=new TA(buffer,true);assert.sameValue(typedArray.byteOffset,1);assert.sameValue(typedArray.constructor,TA);assert.sameValue(Object.getPrototypeOf(typedArray),TA.prototype);}else{assert.throws(RangeError,function(){new TA(buffer,true);},'bad');}},null,['passthrough']);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedCtorIndex.notASelector

theorem unknownProperty : sample "var buffer=new SharedArrayBuffer(32);var obj1={valueOf:function(){return 8;}};var obj2={toString:function(){return 0;}};var items=[[obj1,8,'one'],[obj2,0,'two'],['16',16,'txt'],[-0.999,0,'min']];testWithTypedArrayConstructors(function(TA){items.forEach(function(item){var offset=item[0];var expected=item[1];var name=item[2];var typedArray=new TA(buffer,offset);assert.sameValue(typedArray.byteOffset,expected,name+' x');assert.sameValue(typedArray.constr,TA,name+' c');assert.sameValue(Object.getPrototypeOf(typedArray),TA.prototype,name+' p');});if(TA.BYTES_PER_ELEMENT===1){var typedArray=new TA(buffer,true);assert.sameValue(typedArray.byteOffset,1);assert.sameValue(typedArray.constructor,TA);assert.sameValue(Object.getPrototypeOf(typedArray),TA.prototype);}else{assert.throws(RangeError,function(){new TA(buffer,true);},'bad');}},null,['passthrough']);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedCtorIndex.unknownProperty
end JsProof.Test262.TypedCtorIndex
