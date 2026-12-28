import Test262ArraySizeOrder
import Test262Reflexivity

/-!
Synthetic callback arguments, fresh receivers, duplicate hints,
and a false TypeError assertion when RangeError wins.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArraySizeOrder
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take text datum word number Reader)
open IteratorCopy.Read (endAssertion endObject)
open Assign (lengthKey)
open Arrays
open Arrays.SetLength (Request Invoked Evaluated Applied)
open Objects.Properties (Fields)
open Assignments (ascii)
open Assign (indexKey)
open Iteration
open ArrayLocked.Read (literal fresh)

set_option exponentiation.threshold 4096
set_option maxHeartbeats 2400000

#print axioms JsProof.Test262.ArraySizeOrder.lexAll
#print axioms JsProof.Test262.ArraySizeOrder.parse
#print axioms JsProof.Test262.ArraySizeOrder.verify
#print axioms JsProof.Test262.ArraySizeOrder.installed
#print axioms JsProof.Test262.ArraySizeOrder.property
#print axioms JsProof.Test262.ArraySizeOrder.reset_fresh
#print axioms JsProof.Test262.ArraySizeOrder.locked
#print axioms JsProof.Test262.ArraySizeOrder.pushed
#print axioms JsProof.Test262.ArraySizeOrder.counted
#print axioms JsProof.Test262.ArraySizeOrder.call_body
#print axioms JsProof.Test262.ArraySizeOrder.converted
#print axioms JsProof.Test262.ArraySizeOrder.Called.log
#print axioms JsProof.Test262.ArraySizeOrder.Called.counter
#print axioms JsProof.Test262.ArraySizeOrder.entered
#print axioms JsProof.Test262.ArraySizeOrder.refused
#print axioms JsProof.Test262.ArraySizeOrder.Refusal.read_after
#print axioms JsProof.Test262.ArraySizeOrder.each_hint
#print axioms JsProof.Test262.ArraySizeOrder.observed
#print axioms JsProof.Test262.ArraySizeOrder.one_iff
#print axioms JsProof.Test262.ArraySizeOrder.run_iff
#print axioms JsProof.Test262.ArraySizeOrder.Complete.unique
#print axioms JsProof.Test262.ArraySizeOrder.Complete.sequential
#print axioms JsProof.Test262.ArraySizeOrder.verify_iff
#print axioms JsProof.Test262.ArraySizeOrder.passBoth

def sample (s : String) (helper : Bool) :=
  match lexAll s with
  | .ok ts => (parse ts).any (verify helper)
  | _ => false

def a := "var array=[null];var valueOfCalls=0;var length={valueOf:function(){valueOfCalls+=2;if(valueOfCalls!==2){Object.defineProperty(array,'length',{writable:false});}return array.length;},};assert.throws(TypeError,function(){Object.defineProperty(array,'length',{value:length,writable:true});});assert.sameValue(valueOfCalls,4);array=[];valueOfCalls=10;assert(!Reflect.defineProperty(array,'length',{value:length,writable:true}));assert.sameValue(valueOfCalls,14);"
def b := "var array=[true];var hints=[];var length={};length[Symbol.toPrimitive]=function(hint){hints.push(hint);Object.defineProperty(array,'length',{writable:false});return -0;};assert.throws(TypeError,function(){'use strict';array.length=length;});assert.compareArray(hints,['number','number']);array=[,9];hints=[];assert(!Reflect.set(array,'length',length));assert.compareArray(hints,['number','number']);"

theorem increments : sample a false = true := by kernel_rfl
theorem signed_zero : sample b true = true := by kernel_rfl
theorem escaped : lexAll "'use\\x20strict'" = reject "syntax" "escaped directive outside fragment" := by kernel_rfl

def setup (n : Number) :=
  one (.exotic n) ⟨[some .null],.hints [ascii "number",ascii "number"]⟩ (initial (.exotic n))

theorem overflow_first : (setup .negInfinity).isSome = false := by kernel_rfl
theorem single_hint :
    (one (.exotic .posZero) ⟨[some .null],.hints [ascii "number"]⟩
      (initial (.exotic .posZero))).isSome = false := by kernel_rfl

#print axioms JsProof.Test262.ArraySizeOrder.increments
#print axioms JsProof.Test262.ArraySizeOrder.signed_zero
#print axioms JsProof.Test262.ArraySizeOrder.escaped
#print axioms JsProof.Test262.ArraySizeOrder.overflow_first
#print axioms JsProof.Test262.ArraySizeOrder.single_hint
end JsProof.Test262.ArraySizeOrder
