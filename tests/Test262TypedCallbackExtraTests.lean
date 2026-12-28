import Test262TypedCallbackExtra
import Test262Reflexivity

/-!
Ordinary properties and descending argument histories.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedCallbackExtra
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayStates (targetId callbackId firstId secondId target)
open TypedArrayIndex (Sample Prepared Snapshot)
open ByteConversions (Column atIndex)
open ArrayCallback (Method Invocation Trail)
open KeyedTable.Read (take word text datum Reader Atom)
open Assignments (ascii)
open TypedCallback (Call Check Query)
open TypedCallback.Read (family named finish raises simple same method checks logInit
  expected binding index logTest ret close)

set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.TypedCallbackExtra.lexAll
#print axioms JsProof.Test262.TypedCallbackExtra.parse
#print axioms JsProof.Test262.TypedCallbackExtra.verify
#print axioms JsProof.Test262.TypedCallbackExtra.sound
#print axioms JsProof.Test262.TypedCallbackExtra.passBoth

def sample (s : String) :=
  match lexAll s with
  | .ok ts => (parse ts).any verify
  | _ => false

theorem ignored : sample "testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var sample = new TA(makeCtorArg([4n,6n]));var results=[];sample.foo=7;sample[Symbol(\"key\")]=9;sample.reduceRight(function(){results.push(arguments);},0);assert.sameValue(results.length,2);assert.sameValue(results[0][1],6n);assert.sameValue(results[0][2],1);assert.sameValue(results[1][3],sample);});" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedCallbackExtra.ignored

theorem selectedAlias : sample "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([5,6]));var results=[];var result;sample.foo=\"field\";sample.findLast(function(){results.push(arguments);});assert.sameValue(results.length,2);result=results[0];assert.sameValue(result[0],6);assert.sameValue(result.length,3);result=results[1];assert.sameValue(result[0],5);assert.sameValue(result[2],sample);});" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedCallbackExtra.selectedAlias

theorem wrongOrder : sample "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([5,6]));var results=[];var result;sample.foo=\"field\";sample.findLast(function(){results.push(arguments);});assert.sameValue(results.length,2);result=results[0];assert.sameValue(result[0],5);assert.sameValue(result.length,3);result=results[1];assert.sameValue(result[0],5);assert.sameValue(result[2],sample);});" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedCallbackExtra.wrongOrder

theorem shiftedRead : sample "testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var sample = new TA(makeCtorArg([4n,6n]));var results=[];sample.foo=7;sample[Symbol(\"key\")]=9;sample.reduceRight(function(){results.push(arguments);},0);assert.sameValue(results.length,2);assert.sameValue(results[0][1],6n);assert.sameValue(results[0][2],0);assert.sameValue(results[1][3],sample);});" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedCallbackExtra.shiftedRead

theorem indexWrite : sample "testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var sample = new TA(makeCtorArg([4n,6n]));var results=[];sample[\"0\"]=7;sample[Symbol(\"key\")]=9;sample.reduceRight(function(){results.push(arguments);},0);assert.sameValue(results.length,2);assert.sameValue(results[0][1],6n);assert.sameValue(results[0][2],1);assert.sameValue(results[1][3],sample);});" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedCallbackExtra.indexWrite

theorem missingAssert : sample "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([5,6]));var results=[];var result;sample.foo=\"field\";sample.findLast(function(){results.push(arguments);});assert.sameValue(results.length,2);result=results[0];assert.sameValue(result[0],6);assert.sameValue(result.length,3);result=results[2];assert.sameValue(result[0],5);assert.sameValue(result[2],sample);});" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedCallbackExtra.missingAssert
end JsProof.Test262.TypedCallbackExtra
