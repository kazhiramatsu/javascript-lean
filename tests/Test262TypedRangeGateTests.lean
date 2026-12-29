import Test262TypedRangeGate
import Test262Reflexivity

/-!
Ordered checks, preserved state on failure and parser controls.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRangeGate
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArraySetup (factories)
open TypedArrayStates (Layout targetId target bufferId)
open ByteConversions (Column atIndex)
open DataViews (Bytes)
open TypedArrayIndex (Snapshot exactCell)
open TypedArrayResize (format)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts)
open TypedCallback.Read (binding raises simple same finish nat increment)
open TypedArrays.Ranges (Request Plan Ops Runs prepare live original)
open TypedSetGate (isBig)
open ArrayRange (Copy)

open TypedRange (operations Lookup method filler copy_lookup fill_lookup Roster roster)
open TypedSetTables (Supply Initialized view)
open TypedSetGate (layout)

set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.TypedRangeGate.lexAll
#print axioms JsProof.Test262.TypedRangeGate.parse
#print axioms JsProof.Test262.TypedRangeGate.verify
#print axioms JsProof.Test262.TypedRangeGate.exact_error
#print axioms JsProof.Test262.TypedRangeGate.no_plan
#print axioms JsProof.Test262.TypedRangeGate.distinct_throw
#print axioms JsProof.Test262.TypedRangeGate.verified
#print axioms JsProof.Test262.TypedRangeGate.passBoth

def probe (s : String) :=
  match lexAll s with
  | .ok ts => (parse ts).any verify
  | _ => false

theorem startFirst : probe "var o = { valueOf: function() { throw new Test262Error(); } };var err = { valueOf: function(){throw new Error(\"second\");} };testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg(0));assert.throws(Test262Error,function(){sample.copyWithin(0,o,err);});},null,null,['immutable']);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedRangeGate.startFirst

theorem wrongFirst : probe "var o = { valueOf: function() { throw new Test262Error(); } };var err = { valueOf: function(){throw new Error(\"second\");} };testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg(0));assert.throws(Test262Error,function(){sample.copyWithin(0,err,o);});},null,null,['immutable']);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedRangeGate.wrongFirst

theorem symbolValue : probe "var s=Symbol(1);testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg(1));assert.throws(TypeError,function(){sample.fill(s);});},null,null,['immutable']);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedRangeGate.symbolValue

theorem symbolTarget : probe "var s=Symbol(1);testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg(0));assert.throws(TypeError,function(){sample.copyWithin(s,0);});},null,null,['immutable']);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedRangeGate.symbolTarget

theorem noBigIndex : probe "var o = { valueOf: function() { throw new Test262Error(); } };testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg(0));assert.throws(Test262Error,function(){sample.fill(1n,0,o);});},null,null,['immutable']);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedRangeGate.noBigIndex

theorem localThrow : probe "testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([42n]));var obj = { valueOf: function() { throw new Test262Error(); } };assert.throws(Test262Error,function(){sample.fill(obj);});},null,null,['immutable']);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedRangeGate.localThrow

theorem wrongType : probe "var s=Symbol(1);testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg(0));assert.throws(Test262Error,function(){sample.fill(s);});},null,null,['immutable']);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedRangeGate.wrongType

theorem normal : probe "var o = { valueOf: function() { throw new Test262Error(); } };testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg(0));assert.throws(Test262Error,function(){sample.copyWithin(0,0);});},null,null,['immutable']);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedRangeGate.normal

theorem unbound : probe "var o = { valueOf: function() { throw new Test262Error(); } };testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg(0));assert.throws(Test262Error,function(){sample.copyWithin(0,o,err);});},null,null,['immutable']);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedRangeGate.unbound
end JsProof.Test262.TypedRangeGate
