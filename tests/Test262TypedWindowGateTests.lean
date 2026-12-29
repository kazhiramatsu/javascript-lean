import Test262TypedWindowGate
import Test262Reflexivity

/-!
Ordered checks, preserved state on failure and parser controls.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedWindowGate
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness View)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArraySetup (factories tracks)
open TypedArrayStates (Layout bufferId targetId)
open ByteConversions (Column atIndex)
open DataViews (Bytes)
open TypedArrayIndex (Snapshot)
open TypedArrayResize (format)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts)
open TypedCallback.Read (binding raises simple same finish nat increment)
open TypedArrays.Window (Method Request Span Bound)
open TypedArrays.Species (Arguments Produced Sufficient)
open TypedSpecies (Input original resultId sourceBuffer outputBuffer selection)
open TypedSpeciesDefault (fresh returned produced)

open TypedWindow (Event Memory Setup symId firstId secondId ops initial emit raise)
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096


#print axioms JsProof.Test262.TypedWindowGate.lexAll
#print axioms JsProof.Test262.TypedWindowGate.parse
#print axioms JsProof.Test262.TypedWindowGate.verify
#print axioms JsProof.Test262.TypedWindowGate.failure
#print axioms JsProof.Test262.TypedWindowGate.no_window
#print axioms JsProof.Test262.TypedWindowGate.ordered
#print axioms JsProof.Test262.TypedWindowGate.fresh_error
#print axioms JsProof.Test262.TypedWindowGate.verified
#print axioms JsProof.Test262.TypedWindowGate.passBoth

def probe (s : String) :=
  match lexAll s with
  | .ok ts => (parse ts).any verify
  | _ => false

theorem symbolEnd : probe "var s=Symbol(\"1\");testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg(0));assert.throws(TypeError,function(){sample.slice(0,s);});});" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedWindowGate.symbolEnd

theorem ordinaryBegin : probe "var o1={valueOf:function(){throw new Test262Error();}};var o2={toString:function(){throw new Test262Error();}};testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg(0));assert.throws(Test262Error,function(){sample.subarray(o1);});assert.throws(Test262Error,function(){sample.subarray(o2);});});" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedWindowGate.ordinaryBegin

theorem wrongError : probe "var s=Symbol(\"1\");testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg(0));assert.throws(Test262Error,function(){sample.slice(0,s);});});" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedWindowGate.wrongError

theorem wrongBegin : probe "var s=Symbol(\"1\");testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg(0));assert.throws(TypeError,function(){sample.slice(0,1);});});" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedWindowGate.wrongBegin
end JsProof.Test262.TypedWindowGate
