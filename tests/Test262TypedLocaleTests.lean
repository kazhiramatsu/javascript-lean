import Test262TypedLocale
import Test262Reflexivity

/-!
Ordered checks, preserved state on failure and parser controls.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedLocale
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness View)
open TypedArrayFamily (Family Factory Features)
open TypedArraySetup (factories tracks)
open TypedArrayStates (Layout bufferId targetId)
open ByteConversions (Column atIndex)
open DataViews (Bytes)
open TypedArrayIndex (Snapshot)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts)
open TypedCallback.Read (binding raises simple same finish nat increment)
open TypedSpecies (Input original)
open TypedWindow (Roster roster)
open TypedArrays.Locale (Ran)
open ArrayJoin (Plan Visits)
open TypedRange (Indexed Lookup)
open TypedArrayBrands (Entry resolve)
open Conversion (toStringKey valueOfKey)
open TypedJoin (ReadFrom)

set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096


#print axioms JsProof.Objects.TypedArrays.Locale.ran_iff
#print axioms JsProof.Objects.TypedArrays.Locale.Ran.unique
#print axioms JsProof.Objects.TypedArrays.Locale.Ran.bound
#print axioms JsProof.Objects.TypedArrays.Locale.Ran.complete
#print axioms JsProof.Objects.TypedArrays.Locale.empty
#print axioms JsProof.Objects.TypedArrays.Locale.invoked
#print axioms JsProof.Objects.TypedArrays.Locale.get
#print axioms JsProof.Objects.TypedArrays.Locale.stopped
#print axioms JsProof.Objects.TypedArrays.Locale.interrupted
#print axioms JsProof.Test262.TypedLocale.lexAll
#print axioms JsProof.Test262.TypedLocale.parse
#print axioms JsProof.Test262.TypedLocale.verify
#print axioms JsProof.Test262.TypedLocale.ignores
#print axioms JsProof.Test262.TypedLocale.element
#print axioms JsProof.Test262.TypedLocale.lookup
#print axioms JsProof.Test262.TypedLocale.reads
#print axioms JsProof.Test262.TypedLocale.attempted
#print axioms JsProof.Test262.TypedLocale.witnessed
#print axioms JsProof.Test262.TypedLocale.verified
#print axioms JsProof.Test262.TypedLocale.passBoth

def probeScript (s : String) :=
  match lexAll s with
  | .ok ts => (parse ts).any verify
  | _ => false

theorem directFirst : probeScript "var calls;Number.prototype.toLocaleString=function(){calls++;throw new Test262Error();};testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([5,2]));calls=0;assert.throws(Test262Error,function(){sample.toLocaleString();});assert.sameValue(calls,1);});" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedLocale.directFirst

theorem ownSecond : probeScript "var calls;Number.prototype.toLocaleString=function(){return{toString:function(){calls++;if(calls>1){throw new Test262Error();}}};};testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([5,2]));calls=0;assert.throws(Test262Error,function(){sample.toLocaleString();});assert.sameValue(calls,2);});" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedLocale.ownSecond

theorem fallbackSecond : probeScript "var calls;BigInt.prototype.toLocaleString=function(){return{toString:undefined,valueOf:function(){calls++;if(calls>1){throw new Test262Error();}}};};testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([5n,2n]));calls=0;assert.throws(Test262Error,function(){sample.toLocaleString();});assert.sameValue(calls,2);});" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedLocale.fallbackSecond

theorem badCount : probeScript "var calls;Number.prototype.toLocaleString=function(){calls++;throw new Test262Error();};testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([5,2]));calls=0;assert.throws(Test262Error,function(){sample.toLocaleString();});assert.sameValue(calls,2);});" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedLocale.badCount

theorem beforeReturn : probeScript "var calls;BigInt.prototype.toLocaleString=function(){return\n{toString:function(){calls++;throw new Test262Error();}};};testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([5n,2n]));calls=0;assert.throws(Test262Error,function(){sample.toLocaleString();});assert.sameValue(calls,1);});" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedLocale.beforeReturn

theorem beforePostfix : probeScript "var calls;Number.prototype.toLocaleString=function(){calls\n++;throw new Test262Error();};testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([5,2]));calls=0;assert.throws(Test262Error,function(){sample.toLocaleString();});assert.sameValue(calls,1);});" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedLocale.beforePostfix

theorem missingReset : probeScript "var calls;Number.prototype.toLocaleString=function(){return{toString:function(){calls++;throw new Test262Error();}};};testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([5,2]));assert.throws(Test262Error,function(){sample.toLocaleString();});assert.sameValue(calls,1);});" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedLocale.missingReset

theorem wrongHook : probeScript "var calls;BigInt.prototype.toLocaleString=function(){calls++;throw new Test262Error();};testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([5,2]));calls=0;assert.throws(Test262Error,function(){sample.toLocaleString();});assert.sameValue(calls,1);});" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedLocale.wrongHook

theorem zeroLength : probeScript "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([]));assert.sameValue(sample.toLocaleString(),'');});" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedLocale.zeroLength
end JsProof.Test262.TypedLocale
