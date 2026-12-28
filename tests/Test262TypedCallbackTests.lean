import Test262TypedCallback
import Test262Reflexivity

/-!
Independent callback checks and counterfactual histories.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedCallback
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

set_option maxHeartbeats 3200000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.TypedCallback.lexAll
#print axioms JsProof.Test262.TypedCallback.parse
#print axioms JsProof.Test262.TypedCallback.verify
#print axioms JsProof.Test262.TypedCallback.found
#print axioms JsProof.Test262.TypedCallback.lookup
#print axioms JsProof.Test262.TypedCallback.identity
#print axioms JsProof.Test262.TypedCallback.realize
#print axioms JsProof.Test262.TypedCallback.built
#print axioms JsProof.Test262.TypedCallback.readback
#print axioms JsProof.Test262.TypedCallback.bound
#print axioms JsProof.Test262.TypedCallback.implicit
#print axioms JsProof.Test262.TypedCallback.matched_exit
#print axioms JsProof.Test262.TypedCallback.confirmed
#print axioms JsProof.Test262.TypedCallback.physical
#print axioms JsProof.Test262.TypedCallback.ran
#print axioms JsProof.Test262.TypedCallback.selected
#print axioms JsProof.Test262.TypedCallback.ordered
#print axioms JsProof.Test262.TypedCallback.successful
#print axioms JsProof.Test262.TypedCallback.sound
#print axioms JsProof.Test262.TypedCallback.passBoth
#print axioms JsProof.Objects.TypedArrays.Callback.in_bounds
#print axioms JsProof.Objects.TypedArrays.Callback.direct
#print axioms JsProof.Objects.TypedArrays.Callback.position
#print axioms JsProof.Objects.TypedArrays.Callback.traversed
#print axioms JsProof.Objects.TypedArrays.Callback.checked
#print axioms JsProof.Objects.TypedArrays.Callback.visited

def sample (s : String) :=
  match lexAll s with
  | .ok ts => (parse ts).any verify
  | _ => false

theorem args : sample "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([11,14]));var results=[];sample.every(function(){results.push(arguments);return true;});assert.sameValue(results.length,2);assert.sameValue(results[0].length,3);assert.sameValue(results[1][0],14);assert.sameValue(results[1][1],1);assert.sameValue(results[1][2],sample);});" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedCallback.args

theorem map : sample "testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var sample1=new TA(makeCtorArg([\"1\",\"0\"]));sample1.map(function(){return 13n;});assert.sameValue(sample1[0],1n);assert.sameValue(sample1[1],0n);});" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedCallback.map

theorem folded : sample "testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([4n,9n,5n]));var results=[];sample.reduceRight(function(accumulator){results.push(arguments);return accumulator + 1n;});assert.sameValue(results[1][2],0);assert.sameValue(results[1][0],6n);});" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedCallback.folded

theorem empty : sample "testWithTypedArrayConstructors(function(TA,makeCtorArg){var called=0;new TA(makeCtorArg(0)).some(function(){called++;});assert.sameValue(called,0);});" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedCallback.empty

theorem exception : sample "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg(1));assert.throws(Test262Error,function(){sample.filter(function(){throw new Test262Error();});});});" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedCallback.exception

theorem self : sample "var expected=(function(){return this;})();var thisArg={};testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg(2));var results1=[];sample.forEach(function(){results1.push(this);});assert.sameValue(results1[1],expected);var results2=[];sample.forEach(function(){results2.push(this);},thisArg);assert.sameValue(results2[0],thisArg);});" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedCallback.self

theorem missing : sample "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg(0));var called=false;var predicate=function(){called=true;return true;};var result=sample.findLastIndex(predicate);assert.sameValue(called,false);assert.sameValue(result,-1);});" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedCallback.missing

theorem noseed : sample "testWithTypedArrayConstructors(function(TA,makeCtorArg){var called=0;var ta=new TA(makeCtorArg(0));assert.throws(TypeError,function(){ta.reduce(function(){called++;});});assert.sameValue(called,0);});" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedCallback.noseed

theorem wrongIndex : sample "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([11,14]));var results=[];sample.every(function(){results.push(arguments);return true;});assert.sameValue(results.length,2);assert.sameValue(results[0].length,3);assert.sameValue(results[1][0],14);assert.sameValue(results[1][1],0);assert.sameValue(results[1][2],sample);});" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedCallback.wrongIndex

theorem wrongCount : sample "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([11,14]));var results=[];sample.every(function(){results.push(arguments);return false;});assert.sameValue(results.length,2);assert.sameValue(results[0].length,3);assert.sameValue(results[1][0],14);assert.sameValue(results[1][1],1);assert.sameValue(results[1][2],sample);});" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedCallback.wrongCount

theorem wrongKind : sample "testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var sample1=new TA(makeCtorArg([\"1\",\"0\"]));sample1.map(function(){return 13;});assert.sameValue(sample1[0],1n);assert.sameValue(sample1[1],0n);});" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedCallback.wrongKind

theorem wrongSign : sample "testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([4n,9n,5n]));var results=[];sample.reduceRight(function(accumulator){results.push(arguments);return accumulator - 1n;});assert.sameValue(results[1][2],0);assert.sameValue(results[1][0],6n);});" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedCallback.wrongSign

theorem lineBreak : sample "testWithTypedArrayConstructors(function(TA,makeCtorArg){var called=0;new TA(makeCtorArg(0)).some(function(){called\n++;});assert.sameValue(called,0);});" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedCallback.lineBreak

theorem wrongBinding : sample "var expected=(function(){return this;})();var thisArg={};testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg(2));var results1=[];sample.forEach(function(){results1.push(this);});assert.sameValue(results1[1],thisArg);var results2=[];sample.forEach(function(){results2.push(this);},thisArg);assert.sameValue(results2[0],thisArg);});" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedCallback.wrongBinding

theorem noThrow : sample "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg(1));assert.throws(Test262Error,function(){sample.filter(function(){return undefined;});});});" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedCallback.noThrow

theorem trailing : sample "testWithTypedArrayConstructors(function(TA,makeCtorArg){var called=0;new TA(makeCtorArg(0)).some(function(){called++;});assert.sameValue(called,0);});x();" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedCallback.trailing
end JsProof.Test262.TypedCallback
