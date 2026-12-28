import Test262ArrayPrepare
import Test262Reflexivity

/-!
Synthetic scripts distinguish unresolvable arguments, fresh array
overflow, independent writes, callback observations and early errors.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayPrepare
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text datum Reader)
open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (same)
open IteratorCells (State Memory plain literal realm)
open IteratorCells.Read (binding)
open IteratorCells.Id (root source global mapFn control expected repeated)
open ArrayCallback (Method Invocation Trail)
open Assign (lengthKey indexKey)
open Iteration
open Assignments (ascii)

open ArrayThis (methodName methodId variableSlot)
open IteratorCells.Id (arrayProto arrayCtor)
open ArrayThis.Read (bool eq3 header returned initBool method)
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.ArrayPrepare.lexAll
#print axioms JsProof.Test262.ArrayPrepare.parse
#print axioms JsProof.Test262.ArrayPrepare.verify
#print axioms JsProof.Test262.ArrayPrepare.installed_shape
#print axioms JsProof.Test262.ArrayPrepare.exception_fresh
#print axioms JsProof.Test262.ArrayPrepare.identifies
#print axioms JsProof.Test262.ArrayPrepare.classes_distinct
#print axioms JsProof.Test262.ArrayPrepare.installed_get
#print axioms JsProof.Test262.ArrayPrepare.unresolved_read
#print axioms JsProof.Test262.ArrayPrepare.missing_iff
#print axioms JsProof.Test262.ArrayPrepare.before_callback
#print axioms JsProof.Test262.ArrayPrepare.convert_iff
#print axioms JsProof.Test262.ArrayPrepare.length_own
#print axioms JsProof.Test262.ArrayPrepare.own_length
#print axioms JsProof.Test262.ArrayPrepare.method_receiver
#print axioms JsProof.Test262.ArrayPrepare.first_set
#print axioms JsProof.Test262.ArrayPrepare.second_set
#print axioms JsProof.Test262.ArrayPrepare.first_own
#print axioms JsProof.Test262.ArrayPrepare.exotic_absent
#print axioms JsProof.Test262.ArrayPrepare.ordered
#print axioms JsProof.Test262.ArrayPrepare.two_objects
#print axioms JsProof.Test262.ArrayPrepare.species_nonarray
#print axioms JsProof.Test262.ArrayPrepare.oversized
#print axioms JsProof.Test262.ArrayPrepare.result_array
#print axioms JsProof.Test262.ArrayPrepare.probe_body
#print axioms JsProof.Test262.ArrayPrepare.numeric_capture
#print axioms JsProof.Test262.ArrayPrepare.before_indices
#print axioms JsProof.Test262.ArrayPrepare.conversion_failed
#print axioms JsProof.Test262.ArrayPrepare.two_writes_before_type_error
#print axioms JsProof.Test262.ArrayPrepare.looked_up
#print axioms JsProof.Test262.ArrayPrepare.execute_iff
#print axioms JsProof.Test262.ArrayPrepare.both_observed
#print axioms JsProof.Test262.ArrayPrepare.caught_before_callback
#print axioms JsProof.Test262.ArrayPrepare.run_iff
#print axioms JsProof.Test262.ArrayPrepare.verify_iff
#print axioms JsProof.Test262.ArrayPrepare.passBoth

def sample (s : String) (helper : Bool) :=
  match lexAll s with
  | .ok ts => (parse ts).any (verify helper)
  | _ => false

theorem absentDemo : sample "var arr=new Array(3); assert.throws(ReferenceError,function(){arr.every(foo);},'absent');" false = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayPrepare.absentDemo

theorem resolvedDemo : sample "var arr=new Array(3); assert.throws(ReferenceError,function(){arr.every(undefined);},'absent');" false = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayPrepare.resolvedDemo

theorem badConstructor : sample "var arr=new Array(4294967296); assert.throws(ReferenceError,function(){arr.every(foo);},'absent');" false = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayPrepare.badConstructor

theorem hugeLength : sample "function callbackfn(val,idx,obj){return val>6;} var obj={3:5,length:4294967390}; assert.throws(RangeError,function(){var newArr=Array.prototype.map.call(obj,callbackfn);});" false = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayPrepare.hugeLength

theorem smallLength : sample "function callbackfn(val,idx,obj){return val>6;} var obj={3:5,length:4}; assert.throws(RangeError,function(){var newArr=Array.prototype.map.call(obj,callbackfn);});" false = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayPrepare.smallLength

theorem bothFlags : sample "var firstStepOccured=false;var secondStepOccured=false;function callbackfn(val,idx,obj){return true;}var obj={2:16,3:22,length:{valueOf:function(){firstStepOccured=true;return {};},toString:function(){secondStepOccured=true;return '3';}}};var newArr=Array.prototype.filter.call(obj,callbackfn);assert.sameValue(newArr.length,1);assert.sameValue(newArr[0],16);assert(firstStepOccured); assert(secondStepOccured,'flag');" false = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayPrepare.bothFlags

theorem noFalseResult : sample "var firstStepOccured=false;var secondStepOccured=false;function callbackfn(val,idx,obj){return true;}var obj={2:16,3:22,length:{valueOf:function(){firstStepOccured=true;return {};},toString:function(){secondStepOccured=true;return '3';}}};var newArr=Array.prototype.filter.call(obj,callbackfn);assert.sameValue(newArr.length,1);assert.sameValue(newArr[0],22);assert(firstStepOccured); assert(secondStepOccured,'flag');" false = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayPrepare.noFalseResult

theorem recorder : sample "var testResult=false;var firstStepOccured=false;var secondStepOccured=false;function callbackfn(val,idx,obj){testResult=(val>13);}var obj={2:16,3:22,length:{valueOf:function(){firstStepOccured=true;return {};},toString:function(){secondStepOccured=true;return '3';}}};Array.prototype.forEach.call(obj,callbackfn);assert(testResult);assert(firstStepOccured); assert(secondStepOccured,'flag');" false = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayPrepare.recorder

theorem emptyRange : sample "var testResult=false;var firstStepOccured=false;var secondStepOccured=false;function callbackfn(val,idx,obj){testResult=(val>13);}var obj={2:16,3:22,length:{valueOf:function(){firstStepOccured=true;return {};},toString:function(){secondStepOccured=true;return '0';}}};Array.prototype.forEach.call(obj,callbackfn);assert(testResult);assert(firstStepOccured); assert(secondStepOccured,'flag');" false = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayPrepare.emptyRange

theorem twoObjects : sample "var accessed=false;var firstStepOccured=false;var secondStepOccured=false;function callbackfn(val,idx,obj){accessed=true;}var obj={2:16,3:22,length:{valueOf:function(){firstStepOccured=true;return {};},toString:function(){secondStepOccured=true;return {};}}};assert.throws(TypeError,function(){Array.prototype.forEach.call(obj,callbackfn);});assert.sameValue(accessed,false);assert(firstStepOccured); assert(secondStepOccured,'flag');" false = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayPrepare.twoObjects

theorem unseen : sample "var accessed=false;var firstStepOccured=false;var secondStepOccured=false;function callbackfn(val,idx,obj){accessed=true;}var obj={2:16,3:22,length:{valueOf:function(){firstStepOccured=true;return {};},toString:function(){secondStepOccured=true;return {};}}};assert.throws(TypeError,function(){Array.prototype.forEach.call(obj,callbackfn);});assert.sameValue(accessed,true);assert(firstStepOccured); assert(secondStepOccured,'flag');" false = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayPrepare.unseen

theorem wrongFlag : sample "var accessed=false;var firstStepOccured=false;var secondStepOccured=false;function callbackfn(val,idx,obj){accessed=true;}var obj={2:16,3:22,length:{valueOf:function(){firstStepOccured=true;return {};},toString:function(){secondStepOccured=false;return {};}}};assert.throws(TypeError,function(){Array.prototype.forEach.call(obj,callbackfn);});assert.sameValue(accessed,false);assert(firstStepOccured); assert(secondStepOccured,'flag');" false = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayPrepare.wrongFlag

theorem mapCount : sample "function callbackfn(val,idx,obj){return val<16;}var firstStepOccured=false;var secondStepOccured=false;var obj={2:16,3:22,length:{valueOf:function(){firstStepOccured=true;return {};},toString:function(){secondStepOccured=true;return '3';}}};var newArr=Array.prototype.map.call(obj,callbackfn);assert.sameValue(newArr.length,3);assert(firstStepOccured); assert(secondStepOccured,'flag');" false = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayPrepare.mapCount

theorem foldPath : sample "var valueOfOccured=false;var toStringOccured=false;function callbackfn(prevVal,curVal,idx,obj){return (curVal===16&&idx===2);}var obj={2:16,3:22,length:{valueOf:function(){valueOfOccured=true;return {};},toString:function(){toStringOccured=true;return '3';}}};assert.sameValue(Array.prototype.reduce.call(obj,callbackfn,11),true);assert(valueOfOccured); assert(toStringOccured,'flag');" false = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayPrepare.foldPath

theorem foldWrong : sample "var valueOfOccured=false;var toStringOccured=false;function callbackfn(prevVal,curVal,idx,obj){return (curVal===16&&idx===3);}var obj={2:16,3:22,length:{valueOf:function(){valueOfOccured=true;return {};},toString:function(){toStringOccured=true;return '3';}}};assert.sameValue(Array.prototype.reduce.call(obj,callbackfn,11),true);assert(valueOfOccured); assert(toStringOccured,'flag');" false = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayPrepare.foldWrong

theorem returnLine : sample "var firstStepOccured=false;var secondStepOccured=false;function callbackfn(val,idx,obj){return true;}var obj={2:16,3:22,length:{valueOf:function(){firstStepOccured=true;return /*\n*/ {};},toString:function(){secondStepOccured=true;return '3';}}};var newArr=Array.prototype.filter.call(obj,callbackfn);assert.sameValue(newArr.length,1);assert.sameValue(newArr[0],16);assert(firstStepOccured); assert(secondStepOccured,'flag');" false = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayPrepare.returnLine

theorem extraAssertion : sample "var valueOfOccured=false;var toStringOccured=false;function callbackfn(prevVal,curVal,idx,obj){return (curVal===16&&idx===2);}var obj={2:16,3:22,length:{valueOf:function(){valueOfOccured=true;return {};},toString:function(){toStringOccured=true;return '3';}}};assert.sameValue(Array.prototype.reduce.call(obj,callbackfn,11),true);assert(valueOfOccured); assert(toStringOccured,'flag');assert(false);" false = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayPrepare.extraAssertion
end JsProof.Test262.ArrayPrepare
