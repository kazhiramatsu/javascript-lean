import Test262TypedSetWidth
import Test262Reflexivity

/-!
Ordered checks, preserved state on failure and parser controls.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSetBigInt
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArraySetup (factories)
open TypedArrayStates (Layout targetId target bufferId)
open TypedArrayIndex (Sample Prepared)
open ByteConversions (Column atIndex)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts)
open TypedCallback.Read (binding raises simple same finish nat increment)
open TypedArrays.Transfer (Context End Ops Runs Status Info Phase)

open Assign (lengthKey indexKey)

open TypedSetGate (Lookup lookup)
open TypedArraySetup (Request Detached)
open TypedArrays.Transfer (branded inspect inspect_iff)
open TypedArrays (Capacity Slots Observe)
open TypedSetStore (Edit Edits image Hooks Concrete Representative)
open TypedStaticStore (record)
open TypedSetGate (isBig)
open TypedSetGate.Read (create literal endOf)

open TypedSetPrimitive (State Memory)
open TypedColumn (lane)

set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.TypedSetBigInt.lexAll
#print axioms JsProof.Test262.TypedSetBigInt.parse
#print axioms JsProof.Test262.TypedSetBigInt.verify
#print axioms JsProof.Test262.TypedSetBigInt.narrow_unsigned
#print axioms JsProof.Test262.TypedSetBigInt.narrow_signed
#print axioms JsProof.Test262.TypedSetBigInt.number_rejected
#print axioms JsProof.Test262.TypedSetBigInt.power
#print axioms JsProof.Test262.TypedSetBigInt.Answer.holds
#print axioms JsProof.Test262.TypedSetBigInt.source_literal
#print axioms JsProof.Test262.TypedSetBigInt.advanced
#print axioms JsProof.Test262.TypedSetBigInt.Completed.unchanged
#print axioms JsProof.Test262.TypedSetBigInt.size
#print axioms JsProof.Test262.TypedSetBigInt.represented
#print axioms JsProof.Test262.TypedSetBigInt.ordered
#print axioms JsProof.Test262.TypedSetBigInt.visit
#print axioms JsProof.Test262.TypedSetBigInt.Completed.readback
#print axioms JsProof.Test262.TypedSetBigInt.verified
#print axioms JsProof.Test262.TypedSetBigInt.passBoth

def probe (s : String) :=
  match lexAll s with
  | .ok ts => (parse ts).any verify
  | _ => false

theorem booleans : probe "testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var typedArray=new TA(makeCtorArg(2));typedArray.set([true,false])\nassert.sameValue(typedArray[0],1n);assert.sameValue(typedArray[1],0n);},null,null,[\"immutable\"]);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedSetBigInt.booleans

theorem late_invalid : probe "testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var typedArray=new TA(makeCtorArg(2));typedArray.set([true,false])\nassert.sameValue(typedArray[0],1n);assert.sameValue(typedArray[1],0n);assert.throws(SyntaxError,function(){typedArray.set([\"7n\"]);});},null,null,[\"immutable\"]);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedSetBigInt.late_invalid

theorem empty_integer : probe "testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var typedArray=new TA(makeCtorArg(2));typedArray.set(['',' 2 ']);assert.sameValue(typedArray[0],0n);assert.sameValue(typedArray[1],2n);assert.throws(SyntaxError,function(){typedArray.set([\"Infty\"]);});},null,null,[\"immutable\"]);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedSetBigInt.empty_integer

theorem all_power_results : probe "testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var typedArray=new TA(makeCtorArg(1));assert.throws(TypeError,function(){typedArray.set([+0]);});assert.throws(TypeError,function(){typedArray.set([Math.pow(2,63)]);});assert.throws(TypeError,function(){typedArray.set([-Infinity]);});assert.throws(TypeError,function(){typedArray.set([NaN]);});},null,null,[\"immutable\"]);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedSetBigInt.all_power_results

theorem nullish : probe "testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var typedArray=new TA(makeCtorArg(1));assert.throws(TypeError,function(){typedArray.set([null]);});assert.throws(TypeError,function(){typedArray.set([undefined]);});},null,null,[\"immutable\"]);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedSetBigInt.nullish

theorem unique_symbol : probe "var s=Symbol()\ntestWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var typedArray=new TA(makeCtorArg(2))\nassert.throws(TypeError,function(){typedArray.set([s]);});},null,null,[\"immutable\"]);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedSetBigInt.unique_symbol

theorem wrong_error : probe "testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var typedArray=new TA(makeCtorArg(1));assert.throws(TypeError,function(){typedArray.set([\"7.4\"]);});},null,null,[\"immutable\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedSetBigInt.wrong_error

theorem valid_integer : probe "testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var typedArray=new TA(makeCtorArg(1));assert.throws(SyntaxError,function(){typedArray.set([\"5\"]);});},null,null,[\"immutable\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedSetBigInt.valid_integer

theorem wrong_number : probe "testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var typedArray=new TA(makeCtorArg(1));assert.throws(SyntaxError,function(){typedArray.set([Math.pow(2,63)]);});},null,null,[\"immutable\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedSetBigInt.wrong_number

theorem unknown_op : probe "testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var typedArray=new TA(makeCtorArg(1));assert.throws(TypeError,function(){typedArray.set([+0]);});assert.throws(TypeError,function(){typedArray.set([Math.abs(2,63)]);});assert.throws(TypeError,function(){typedArray.set([-Infinity]);});assert.throws(TypeError,function(){typedArray.set([NaN]);});},null,null,[\"immutable\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedSetBigInt.unknown_op

theorem swapped : probe "testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var typedArray=new TA(makeCtorArg(2));typedArray.set([true,false])\nassert.sameValue(typedArray[0],1n);assert.sameValue(typedArray[1],1n);},null,null,[\"immutable\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedSetBigInt.swapped

theorem missing_break : probe "testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var typedArray=new TA(makeCtorArg(2));typedArray.set([true,false]) assert.sameValue(typedArray[0],1n);assert.sameValue(typedArray[1],0n);},null,null,[\"immutable\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedSetBigInt.missing_break

theorem wrong_family : probe "testWithTypedArrayConstructors(function(TA,makeCtorArg){var typedArray=new TA(makeCtorArg(1));assert.throws(TypeError,function(){typedArray.set([+0]);});assert.throws(TypeError,function(){typedArray.set([Math.pow(2,63)]);});assert.throws(TypeError,function(){typedArray.set([-Infinity]);});assert.throws(TypeError,function(){typedArray.set([NaN]);});},null,null,[\"immutable\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedSetBigInt.wrong_family

theorem unknown_binding : probe "testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var typedArray=new TA(makeCtorArg(2))\nassert.throws(TypeError,function(){typedArray.set([s]);});},null,null,[\"immutable\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedSetBigInt.unknown_binding

theorem capacity_zero : probe "testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var typedArray=new TA(makeCtorArg(0));assert.throws(TypeError,function(){typedArray.set([2]);});},null,null,[\"immutable\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedSetBigInt.capacity_zero
#print axioms JsProof.Test262.TypedSetWidth.parse
#print axioms JsProof.Test262.TypedSetWidth.verify
#print axioms JsProof.Test262.TypedSetWidth.verified
#print axioms JsProof.Test262.TypedSetWidth.passBoth

def proofWidth (s : String) :=
  match lexAll s with
  | .ok ts => (TypedSetWidth.parse ts).any TypedSetWidth.verify
  | _ => false

theorem example_signed : proofWidth "var vals=[18446744073709551619n,9223372036854775808n,];var typedArray=new BigInt64Array(vals.length);typedArray.set(vals);assert.sameValue(typedArray[0],3n);assert.sameValue(typedArray[1],-9223372036854775808n);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedSetBigInt.example_signed

theorem example_unsigned : proofWidth "var vals=[-1n,-18446744073709551619n,];var typedArray=new BigUint64Array(vals.length);typedArray.set(vals);assert.sameValue(typedArray[0],18446744073709551615n);assert.sameValue(typedArray[1],18446744073709551613n);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedSetBigInt.example_unsigned

theorem signed_error : proofWidth "var vals=[9223372036854775809n,];var typedArray=new BigInt64Array(vals.length);typedArray.set(vals);assert.sameValue(typedArray[0],9223372036854775809n);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedSetBigInt.signed_error

theorem unsigned_error : proofWidth "var vals=[-3n,];var typedArray=new BigUint64Array(vals.length);typedArray.set(vals);assert.sameValue(typedArray[0],-3n);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedSetBigInt.unsigned_error

theorem non_big : proofWidth "var vals=[4,];var typedArray=new BigUint64Array(vals.length);typedArray.set(vals);assert.sameValue(typedArray[0],4n);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedSetBigInt.non_big

theorem missing_cell : proofWidth "var vals=[1n,2n,];var typedArray=new BigUint64Array(vals.length);typedArray.set(vals);assert.sameValue(typedArray[0],1n);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedSetBigInt.missing_cell
end JsProof.Test262.TypedSetBigInt
