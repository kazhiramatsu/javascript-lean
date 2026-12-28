import Test262TypedSetPrimitive
import Test262Reflexivity

/-!
Ordered checks, preserved state on failure and parser controls.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSetPrimitive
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
open TypedArrays.Species (number)
open Assign (lengthKey indexKey)

open TypedSetGate (Origin Claim Call sample secondary layout isBig Lookup lookup)
open TypedArraySetup (Request Detached)
open TypedArrays.Transfer (branded inspect inspect_iff)
open TypedArrays (Capacity Slots Observe)
open TypedSetStore (Edit Edits image Hooks Concrete Representative)
open TypedStaticStore (record)
open TypedSetGate (isBig)
open TypedSetGate.Read (create literal endOf)

set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.TypedSetPrimitive.lexAll
#print axioms JsProof.Test262.TypedSetPrimitive.parse
#print axioms JsProof.Test262.TypedSetPrimitive.verify
#print axioms JsProof.Test262.TypedSetPrimitive.nullish
#print axioms JsProof.Test262.TypedSetPrimitive.boxed
#print axioms JsProof.Test262.TypedSetPrimitive.Boxed.length
#print axioms JsProof.Test262.TypedSetPrimitive.Boxed.unit
#print axioms JsProof.Test262.TypedSetPrimitive.primitive_no_length
#print axioms JsProof.Test262.TypedSetPrimitive.represented
#print axioms JsProof.Test262.TypedSetPrimitive.integer
#print axioms JsProof.Test262.TypedSetPrimitive.integer_invalid
#print axioms JsProof.Test262.TypedSetPrimitive.integer_wrong
#print axioms JsProof.Test262.TypedSetPrimitive.numeric
#print axioms JsProof.Test262.TypedSetPrimitive.stored
#print axioms JsProof.Test262.TypedSetPrimitive.realized
#print axioms JsProof.Test262.TypedSetPrimitive.executed
#print axioms JsProof.Test262.TypedSetPrimitive.Executes.unique
#print axioms JsProof.Test262.TypedSetPrimitive.OutcomeOf.returned
#print axioms JsProof.Test262.TypedSetPrimitive.OutcomeOf.rejected
#print axioms JsProof.Test262.TypedSetPrimitive.All.find
#print axioms JsProof.Test262.TypedSetPrimitive.OutcomeOf.readable
#print axioms JsProof.Test262.TypedSetPrimitive.Executes.readback
#print axioms JsProof.Test262.TypedSetPrimitive.verified
#print axioms JsProof.Test262.TypedSetPrimitive.passBoth
#print axioms JsProof.Test262.TypedSetPrimitive.checked
#print axioms JsProof.Test262.TypedSetPrimitive.Correct.modes
#print axioms JsProof.Test262.TypedSetPrimitive.disputed
#print axioms JsProof.Test262.TypedSetPrimitive.Mismatch.refutes

def probe (s : String) :=
  match lexAll s with
  | .ok ts => (parse ts).any verify
  | _ => false

theorem digits_big : probe "testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var t=new TA(makeCtorArg([0n,0n,0n,0n]));t.set(\"24\",1);assert.compareArray(t,[0n,2n,4n,0n]);},null,null,[\"immutable\"]);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedSetPrimitive.digits_big

theorem missing_length : probe "testWithTypedArrayConstructors(function(TA,makeCtorArg){var ta1=new TA(makeCtorArg([0,0,0,0]));ta1.set(false);assert.compareArray(ta1,[0,0,0,0]);var ta2=new TA(makeCtorArg([0,0,0,0]));ta2.set(-7,2);assert.compareArray(ta2,[0,0,0,0]);var ta3=new TA(makeCtorArg([0,0,0,0]));ta3.set(Symbol());assert.compareArray(ta3,[0,0,0,0]);var ta4=new TA(makeCtorArg([0,0,0,0]));ta4.set(Symbol('txt'),0);assert.compareArray(ta4,[0,0,0,0]);var ta5=new TA(makeCtorArg([0,0,0,0]));ta5.set(13n);assert.compareArray(ta5,[0,0,0,0]);},null,null,[\"immutable\"]);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedSetPrimitive.missing_length

theorem empty_string : probe "testWithTypedArrayConstructors(function(TA,makeCtorArg){var t=new TA(makeCtorArg([0,0,0,0]));t.set('');assert.compareArray(t,[0,0,0,0]);},null,null,[\"immutable\"]);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedSetPrimitive.empty_string

theorem null_not_empty : probe "testWithTypedArrayConstructors(function(TA,makeCtorArg){var t=new TA(makeCtorArg([0,0,0,0]));t.set(null);assert.compareArray(t,[0,0,0,0]);},null,null,[\"immutable\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedSetPrimitive.null_not_empty

theorem undefined_not_empty : probe "testWithTypedArrayConstructors(function(TA,makeCtorArg){var t=new TA(makeCtorArg([0,0,0,0]));t.set(undefined);assert.compareArray(t,[0,0,0,0]);},null,null,[\"immutable\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedSetPrimitive.undefined_not_empty

theorem range_error : probe "testWithTypedArrayConstructors(function(TA,makeCtorArg){var t=new TA(makeCtorArg([0,0,0,0]));t.set(\"24\",3);assert.compareArray(t,[0,2,4,0]);},null,null,[\"immutable\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedSetPrimitive.range_error

theorem one_out_of_order : probe "testWithTypedArrayConstructors(function(TA,makeCtorArg){var t=new TA(makeCtorArg([0,0,0,0]));t.set(\"24\",1);assert.compareArray(t,[0,4,2,0]);},null,null,[\"immutable\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedSetPrimitive.one_out_of_order

theorem wrong_receiver : probe "testWithTypedArrayConstructors(function(TA,makeCtorArg){var t=new TA(makeCtorArg([0,0,0,0]));ta1.set(\"24\",1);assert.compareArray(t,[0,2,4,0]);},null,null,[\"immutable\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedSetPrimitive.wrong_receiver

theorem second_write : probe "testWithTypedArrayConstructors(function(TA,makeCtorArg){var t=new TA(makeCtorArg([0,0,0,0]));t.set('1');t.set(\"24\",1);assert.compareArray(t,[0,2,4,0]);},null,null,[\"immutable\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedSetPrimitive.second_write

theorem duplicate_binding : probe "testWithTypedArrayConstructors(function(TA,makeCtorArg){var ta1=new TA(makeCtorArg([0,0,0,0]));ta1.set(false);assert.compareArray(ta1,[0,0,0,0]);var ta1=new TA(makeCtorArg([0,0,0,0]));ta1.set(-7,2);assert.compareArray(ta1,[0,0,0,0]);var ta3=new TA(makeCtorArg([0,0,0,0]));ta3.set(Symbol());assert.compareArray(ta3,[0,0,0,0]);var ta4=new TA(makeCtorArg([0,0,0,0]));ta4.set(Symbol('txt'),0);assert.compareArray(ta4,[0,0,0,0]);var ta5=new TA(makeCtorArg([0,0,0,0]));ta5.set(13n);assert.compareArray(ta5,[0,0,0,0]);},null,null,[\"immutable\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedSetPrimitive.duplicate_binding

theorem method_tail : probe "testWithTypedArrayConstructors(function(TA,makeCtorArg){var t=new TA(makeCtorArg([0,0,0,0]));t.set(\"24\",1);assert.compareArray(t,[0,2,4,0]);},null,null,[\"immutable\"]);t=0;" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedSetPrimitive.method_tail

theorem wrong_diagnostic : probe "testWithTypedArrayConstructors(function(TA,makeCtorArg){var t=new TA(makeCtorArg(4));assert.throws(TypeError,function(){t.set(false);});},null,null,[\"immutable\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedSetPrimitive.wrong_diagnostic

def digitsSource : String := "testWithTypedArrayConstructors(function(TA,makeCtorArg){var t=new TA(makeCtorArg([0,0,0,0]));t.set(\"24\",1);assert.compareArray(t,[0,2,4,0]);},null,null,[\"immutable\"]);"
def staleSource : String := "testWithTypedArrayConstructors(function(TA,makeCtorArg){var t=new TA(makeCtorArg([0,0,0,0]));t.set(\"24\",1);assert.compareArray(t,[0,0,0,0]);},null,null,[\"immutable\"]);"
def nullSource : String := "testWithTypedArrayConstructors(function(TA,makeCtorArg){var t=new TA(makeCtorArg(4));assert.throws(TypeError,function(){t.set(null);});},null,null,[\"immutable\"]);"
def undefSource : String := "testWithTypedArrayConstructors(function(TA,makeCtorArg){var t=new TA(makeCtorArg(4));assert.throws(TypeError,function(){t.set(undefined);});},null,null,[\"immutable\"]);"
def digitsImage : Result := .cells [.number (.ofNat 0),.number (.ofNat 2),.number (.ofNat 4),.number (.ofNat 0)]
def staleImage : Result := .cells (List.replicate 4 (.number (.ofNat 0)))

theorem digits_ok : Correct digitsSource := checked (by kernel_rfl)
theorem digits_modes (strict : Bool) : Pass strict (script strict digitsSource) := digits_ok.modes (by kernel_rfl) strict
theorem digits_stale : Mismatch staleSource digitsImage staleImage := disputed (by kernel_rfl)
theorem digits_refuted : ¬ Correct staleSource := digits_stale.refutes
theorem null_error : Correct nullSource := checked (by kernel_rfl)
theorem undefined_error : Correct undefSource := checked (by kernel_rfl)

#print axioms JsProof.Test262.TypedSetPrimitive.digits_ok
#print axioms JsProof.Test262.TypedSetPrimitive.digits_modes
#print axioms JsProof.Test262.TypedSetPrimitive.digits_stale
#print axioms JsProof.Test262.TypedSetPrimitive.digits_refuted
#print axioms JsProof.Test262.TypedSetPrimitive.null_error
#print axioms JsProof.Test262.TypedSetPrimitive.undefined_error

end JsProof.Test262.TypedSetPrimitive
