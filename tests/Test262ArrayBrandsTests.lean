import Test262ArrayBrands
import Test262Reflexivity

/-!
Independent digit-box and JSON tag probes with rejecting controls.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayBrands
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
open ArrayPrepare.Read (small assertTrue)
open IteratorCells.Read (value elements)
open IteratorMutate (setValue assigned)
open ArrayThis (checkedField checked_get)
open ArrayPrepare (installed available functionProto callId)
open ArrayPrepare.Read (returning)
open IteratorCells.Read (declaration)
open ArrayOrder.Read (post)
open IteratorCells.Id (stringProto objectCtor)
open ArrayInherited (lookup)
open ArrayCallback (Event Executes)

set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.ArrayBrands.lexAll
#print axioms JsProof.Test262.ArrayBrands.parse
#print axioms JsProof.Test262.ArrayBrands.verify
#print axioms JsProof.Test262.ArrayBrands.installed_box
#print axioms JsProof.Test262.ArrayBrands.receiver_own
#print axioms JsProof.Test262.ArrayBrands.receiver_length
#print axioms JsProof.Test262.ArrayBrands.installed_json
#print axioms JsProof.Test262.ArrayBrands.digit_iff
#print axioms JsProof.Test262.ArrayBrands.tag_uses_symbol
#print axioms JsProof.Test262.ArrayBrands.digit_called
#print axioms JsProof.Test262.ArrayBrands.json_frame
#print axioms JsProof.Test262.ArrayBrands.json_string
#print axioms JsProof.Test262.ArrayBrands.trace_bound
#print axioms JsProof.Test262.ArrayBrands.drive_iff
#print axioms JsProof.Test262.ArrayBrands.no_inherited_index
#print axioms JsProof.Test262.ArrayBrands.reads_before_visiting
#print axioms JsProof.Test262.ArrayBrands.distinct
#print axioms JsProof.Test262.ArrayBrands.run_iff
#print axioms JsProof.Test262.ArrayBrands.verify_iff
#print axioms JsProof.Test262.ArrayBrands.passBoth

def sample (s : String) (helper : Bool) :=
  match lexAll s with
  | .ok ts => (parse ts).any (verify helper)
  | _ => false

theorem every : sample "function callbackfn1(val,idx,obj){return parseInt(val,10)>4;}function callbackfn2(val,idx,obj){return parseInt(val,10)>6;}var str=new String('565');String.prototype[3]='1';assert(Array.prototype.every.call(str,callbackfn1));assert.sameValue(Array.prototype.every.call(str,callbackfn2),false);" false = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayBrands.every

theorem short : sample "function callbackfn1(val,idx,obj){return parseInt(val,10)>4;}function callbackfn2(val,idx,obj){return parseInt(val,10)>6;}var str=new String('505');String.prototype[3]='1';assert(Array.prototype.every.call(str,callbackfn1));assert.sameValue(Array.prototype.every.call(str,callbackfn2),false);" false = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayBrands.short

theorem someValue : sample "function callbackfn1(val,idx,obj){return parseInt(val,10)>4;}function callbackfn2(val,idx,obj){return parseInt(val,10)>6;}var str=new String('1502');String.prototype[4]='9';assert(Array.prototype.some.call(str,callbackfn1));assert.sameValue(Array.prototype.some.call(str,callbackfn2),false);" false = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayBrands.someValue

theorem missing : sample "function callbackfn1(val,idx,obj){return parseInt(val,10)>4;}function callbackfn2(val,idx,obj){return parseInt(val,10)>6;}var str=new String('1002');String.prototype[4]='9';assert(Array.prototype.some.call(str,callbackfn1));assert.sameValue(Array.prototype.some.call(str,callbackfn2),false);" false = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayBrands.missing

theorem mapDigits : sample "function callbackfn(val,idx,obj){return parseInt(val,10)>0;}var str=new String('22');String.prototype[3]='0';var testResult=Array.prototype.map.call(str,callbackfn);assert.sameValue(testResult.length,2);" false = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayBrands.mapDigits

theorem rejectDigit : sample "function callbackfn(val,idx,obj){return parseInt(val,10)>0;}var str=new String('2Q');String.prototype[3]='0';var testResult=Array.prototype.map.call(str,callbackfn);assert.sameValue(testResult.length,2);" false = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayBrands.rejectDigit

theorem rejectBase : sample "function callbackfn(val,idx,obj){return parseInt(val,16)>0;}var str=new String('22');String.prototype[3]='0';var testResult=Array.prototype.map.call(str,callbackfn);assert.sameValue(testResult.length,2);" false = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayBrands.rejectBase

theorem rejectParent : sample "function callbackfn(val,idx,obj){return parseInt(val,10)>0;}var str=new String('22');String.prototype[1]='0';var testResult=Array.prototype.map.call(str,callbackfn);assert.sameValue(testResult.length,2);" false = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayBrands.rejectParent

theorem filterTag : sample "function callbackfn(val,idx,obj){return \"[object JSON]\"===Object.prototype.toString.call(JSON);}JSON.length=4;JSON[2]=8;var newArr=Array.prototype.filter.call(JSON,callbackfn);assert.sameValue(newArr[0],8);" false = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayBrands.filterTag

theorem wrongTag : sample "function callbackfn(val,idx,obj){return \"[object Object]\"===Object.prototype.toString.call(JSON);}JSON.length=4;JSON[2]=8;var newArr=Array.prototype.filter.call(JSON,callbackfn);assert.sameValue(newArr[0],8);" false = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayBrands.wrongTag

theorem inaccessible : sample "function callbackfn(val,idx,obj){return \"[object JSON]\"===Object.prototype.toString.call(JSON);}JSON.length=1;JSON[2]=8;var newArr=Array.prototype.filter.call(JSON,callbackfn);assert.sameValue(newArr[0],8);" false = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayBrands.inaccessible

theorem wrongSlot : sample "function callbackfn(val,idx,obj){return \"[object JSON]\"===Object.prototype.toString.call(JSON);}JSON.length=4;JSON[2]=8;var newArr=Array.prototype.filter.call(JSON,callbackfn);assert.sameValue(newArr[2],8);" false = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayBrands.wrongSlot

#print axioms JsProof.Objects.ArrayCallback.ready_length
#print axioms JsProof.Objects.ArrayCallback.Executes.after_conversion

#print axioms JsProof.Objects.ArrayCallback.Executes.after_numeric_length
end JsProof.Test262.ArrayBrands
