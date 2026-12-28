import Test262ArrayNeedle
import Test262Reflexivity

/-!
Strict equality, aliasing, search offsets and numeric rounding controls.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayNeedle
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text datum number Reader)
open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (same)
open IteratorCells (State Memory plain literal wrappers)
open IteratorCells.Read (binding value)
open IteratorCells.Id (root source control expected arrayProto arrayCtor objectCtor)
open Assign (lengthKey indexKey)
open ArrayThis (checkedField checked_get)
open ArrayThis.Read (returned)
open ArrayDelete.Read (location)
open ArraySearch (Method Request)
open ArraySearch.Gap (Replayed Accounted)
open ArrayHost (methodName methodRef ops plain_ops)
open ArrayZero (arrayText joinId intrinsic)
open Compound.ArithmeticNumber (quotient)

set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.ArrayNeedle.lexAll
#print axioms JsProof.Test262.ArrayNeedle.parse
#print axioms JsProof.Test262.ArrayNeedle.verify
#print axioms JsProof.Test262.ArrayNeedle.array_created
#print axioms JsProof.Test262.ArrayNeedle.ratio_evaluated
#print axioms JsProof.Test262.ArrayNeedle.nested_item
#print axioms JsProof.Test262.ArrayNeedle.signed_quotients
#print axioms JsProof.Test262.ArrayNeedle.actuals_iff
#print axioms JsProof.Test262.ArrayNeedle.new_object
#print axioms JsProof.Test262.ArrayNeedle.fresh_distinct
#print axioms JsProof.Test262.ArrayNeedle.explicit_conversion
#print axioms JsProof.Test262.ArrayNeedle.update_iff
#print axioms JsProof.Test262.ArrayNeedle.initialize_iff
#print axioms JsProof.Test262.ArrayNeedle.one_element
#print axioms JsProof.Test262.ArrayNeedle.act_iff
#print axioms JsProof.Test262.ArrayNeedle.first_or_miss
#print axioms JsProof.Test262.ArrayNeedle.positive_zero
#print axioms JsProof.Test262.ArrayNeedle.sequence_iff
#print axioms JsProof.Test262.ArrayNeedle.run_iff
#print axioms JsProof.Test262.ArrayNeedle.verify_iff
#print axioms JsProof.Test262.ArrayNeedle.passBoth

def sample (s : String) (helper : Bool) :=
  match lexAll s with
  | .ok ts => (parse ts).any (verify helper)
  | _ => false

theorem large_and_infinite : sample "var a=new Array();a[76543]=5.5;a[3]=1E+309;assert.sameValue(a.lastIndexOf(5.5),76543);assert.sameValue(a.indexOf(Infinity),3);" false = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayNeedle.large_and_infinite

theorem object_identity : sample "var a=new Array();a[18]=new Object();a[99]=undefined;assert.sameValue(a.lastIndexOf(new Object()),-1);assert.sameValue(a.indexOf(undefined),99);" false = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayNeedle.object_identity

theorem distinct_types : sample "var a=new Array(false,true,'1',1,-0,+0);assert.sameValue(a.indexOf(1),3);assert.sameValue(a.lastIndexOf(-0),5);" false = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayNeedle.distinct_types

theorem nan_misses : sample "var a=new Array(NaN,2,NaN);assert.sameValue(a.lastIndexOf(NaN),-1);" false = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayNeedle.nan_misses

theorem numeric_length : sample "var a=new Array(5);assert.sameValue(a.lastIndexOf(5),-1);" false = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayNeedle.numeric_length

theorem explicit_join : sample "var b=new Array('foo');var a=new Array('foo',b,true);assert.sameValue(a.lastIndexOf(b.toString()),0);assert.sameValue(a.indexOf(b),1);" false = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayNeedle.explicit_join

theorem approximation : sample "var obj={toString:function(){return 8}};var one=8;var _float=-(4/3);var a=new Array(obj,one,-1.3333333333333,_float);assert.sameValue(a.indexOf(-(4/3)),3);assert.sameValue(a.indexOf(8),1);" false = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayNeedle.approximation

theorem offset_reciprocal : sample "assert.sameValue(2/[false].indexOf(false,-0),+Infinity)" false = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayNeedle.offset_reciprocal

theorem reverse_zero : sample "assert.sameValue(-2/[3].lastIndexOf(3,-0),-Infinity);" false = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayNeedle.reverse_zero

theorem no_hole : sample "var a=new Array(9);assert.sameValue(a.indexOf(undefined),0);" false = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayNeedle.no_hole

theorem invalid_exponent : sample "var a=new Array(1E +309);assert.sameValue(a.indexOf(Infinity),0);" false = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayNeedle.invalid_exponent

theorem no_coerce : sample "var b=new Array('str');var a=new Array(b);assert.sameValue(a.lastIndexOf('str'),0);" false = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayNeedle.no_coerce

theorem wrong_sign : sample "assert.sameValue(2/[8].lastIndexOf(8,-0),-Infinity)" false = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayNeedle.wrong_sign

theorem unknown_binding : sample "var a=new Array(5,obj);assert.sameValue(a.indexOf(5),0);" false = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayNeedle.unknown_binding

#print axioms JsProof.Objects.ArraySearch.Gap.accounted
#print axioms JsProof.Objects.ArraySearch.Gap.run_first
#print axioms JsProof.Objects.ArraySearch.Gap.zero_answer
end JsProof.Test262.ArrayNeedle
