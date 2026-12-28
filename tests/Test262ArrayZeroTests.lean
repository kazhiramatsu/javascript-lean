import Test262ArrayZero
import Test262Reflexivity

/-!
Synthetic array-like length overrides, inherited conversions, primitive
returns, allocation brands and rejected observations.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayZero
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
open ArrayCallback.Gap (Replayed)
open ArrayPrepare (installed available functionProto callId)
open ArrayInherited (spawn child ctor lookup)
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.ArrayZero.lexAll
#print axioms JsProof.Test262.ArrayZero.parse
#print axioms JsProof.Test262.ArrayZero.verify
#print axioms JsProof.Test262.ArrayZero.joined
#print axioms JsProof.Test262.ArrayZero.via_join
#print axioms JsProof.Test262.ArrayZero.via_coercion
#print axioms JsProof.Test262.ArrayZero.empty_number
#print axioms JsProof.Test262.ArrayZero.literal_source
#print axioms JsProof.Test262.ArrayZero.before_assignment
#print axioms JsProof.Test262.ArrayZero.override
#print axioms JsProof.Test262.ArrayZero.hidden_length
#print axioms JsProof.Test262.ArrayZero.allocation
#print axioms JsProof.Test262.ArrayZero.execute_iff
#print axioms JsProof.Test262.ArrayZero.species_created
#print axioms JsProof.Test262.ArrayZero.child_fresh
#print axioms JsProof.Test262.ArrayZero.zero_view
#print axioms JsProof.Test262.ArrayZero.zero_ready
#print axioms JsProof.Test262.ArrayZero.measured
#print axioms JsProof.Test262.ArrayZero.inherited_zero
#print axioms JsProof.Test262.ArrayZero.accept_iff
#print axioms JsProof.Test262.ArrayZero.run_iff
#print axioms JsProof.Test262.ArrayZero.no_visits
#print axioms JsProof.Test262.ArrayZero.verify_iff
#print axioms JsProof.Test262.ArrayZero.passBoth

def sample (s : String) (helper : Bool) :=
  match lexAll s with
  | .ok ts => (parse ts).any (verify helper)
  | _ => false

theorem ownNumberResult : sample "function callbackfn(val,idx,obj){return val>7;}var Foo=function(){};Foo.prototype=[19,22];var obj=new Foo();obj.length=null;var testResult=Array.prototype.map.call(obj,callbackfn);assert.sameValue(testResult.length,0);" false = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayZero.ownNumberResult

theorem zeroText : sample "function callbackfn(val,idx,obj){return val>7;}var Foo=function(){};Foo.prototype=[19,22];var obj=new Foo();obj.length='0';var testResult=Array.prototype.map.call(obj,callbackfn);assert.sameValue(testResult.length,0);" false = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayZero.zeroText

theorem noPositive : sample "function callbackfn(val,idx,obj){return val>7;}var Foo=function(){};Foo.prototype=[19,22];var obj=new Foo();obj.length=1;var testResult=Array.prototype.map.call(obj,callbackfn);assert.sameValue(testResult.length,0);" false = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayZero.noPositive

theorem ownNumberInput : sample "var accessed=false;function callbackfn(val,idx,obj){accessed=true;return val>7;}var Foo=function(){};Foo.prototype=[19,22];var obj=new Foo();obj.length={valueOf:function(){return 0;}};var testResult=Array.prototype.map.call(obj,callbackfn);assert.sameValue(testResult.length,0);" false = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayZero.ownNumberInput

theorem splitReturn : sample "var accessed=false;function callbackfn(val,idx,obj){accessed=true;return val>7;}var Foo=function(){};Foo.prototype=[19,22];var obj=new Foo();obj.length={valueOf:function(){return /*\n*/0;}};var testResult=Array.prototype.map.call(obj,callbackfn);assert.sameValue(testResult.length,0);" false = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayZero.splitReturn

theorem arrayCoercion : sample "function Foo(){} Foo.prototype=[4,5,6,7];var f=new Foo(); f.length=[];function cb(){} var a=Array.prototype.map.call(f,cb);assert(Array.isArray(a));assert.sameValue(a.length,0);" false = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayZero.arrayCoercion

theorem arrayCount : sample "function Foo(){} Foo.prototype=[4,5,6,7];var f=new Foo(); f.length=[];function cb(){} var a=Array.prototype.map.call(f,cb);assert(Array.isArray(a));assert.sameValue(a.length,4);" false = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayZero.arrayCount

theorem ownString : sample "function Foo(){} Foo.prototype=[4,5,6,7];var f=new Foo(); var o={toString:function(){return '00';}};f.length=o;function cb(){} var a=Array.prototype.map.call(f,cb);assert(Array.isArray(a));assert.sameValue(a.length,0);" false = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayZero.ownString

theorem positiveText : sample "function Foo(){} Foo.prototype=[4,5,6,7];var f=new Foo(); var o={toString:function(){return '4';}};f.length=o;function cb(){} var a=Array.prototype.map.call(f,cb);assert(Array.isArray(a));assert.sameValue(a.length,0);" false = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayZero.positiveText

theorem noChange : sample "var accessed=true;function callbackfn(val,idx,obj){accessed=false;}var result=[].forEach(callbackfn);assert.sameValue(typeof result,'undefined');assert.sameValue(accessed,true);" false = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayZero.noChange

theorem wrongMarker : sample "var accessed=true;function callbackfn(val,idx,obj){accessed=false;}var result=[].forEach(callbackfn);assert.sameValue(typeof result,'undefined');assert.sameValue(accessed,false);" false = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayZero.wrongMarker

theorem resultArray : sample "var newArr=['sample'].map(function(){});assert(Array.isArray(newArr));" false = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayZero.resultArray

theorem noItems : sample "function cb(){}var a=[].filter(cb);assert(Array.isArray(a));assert.sameValue(a.length,0,'empty');" false = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayZero.noItems

theorem objectTruth : sample "function callbackfn(val,idx,obj){return new Array(2);}assert([0].some(callbackfn));" false = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayZero.objectTruth

theorem badSize : sample "function callbackfn(val,idx,obj){return new Array(4294967297);}assert([0].some(callbackfn));" false = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayZero.badSize

theorem extraClause : sample "function Foo(){} Foo.prototype=[4,5,6,7];var f=new Foo(); var o={toString:function(){return '00';}};f.length=o;function cb(){} var a=Array.prototype.map.call(f,cb);assert(Array.isArray(a));assert.sameValue(a.length,0);assert(false);" false = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayZero.extraClause
end JsProof.Test262.ArrayZero
