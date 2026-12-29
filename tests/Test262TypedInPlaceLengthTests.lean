import Test262TypedInPlaceLength
import Test262Reflexivity

/-!
Counter timing and alias controls for the two mutating methods.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedInPlaceLength
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.TypedInPlaceLength.compared
#print axioms JsProof.Test262.TypedInPlaceLength.silent
#print axioms JsProof.Test262.TypedInPlaceLength.run
#print axioms JsProof.Test262.TypedInPlaceLength.verified
#print axioms JsProof.Test262.TypedInPlaceLength.passBoth

def probe (a : Area) (s : String) := match lexAll s with
  | .ok ts => (parse a ts).any (verify a)
  | _ => false

theorem hidden : probe .reverse "var getCalls=0;var desc={get:function getLen(){getCalls++;return 0;}};Object.defineProperty(TypedArray.prototype,'length',desc);testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([5n,2n]));Object.defineProperty(TA.prototype,'length',desc);Object.defineProperty(sample,'length',desc);sample.reverse();assert.sameValue(getCalls,0);},null,['passthrough']);" = true := by kernel_rfl
theorem postReads : probe .sort "var getCalls=0;var desc={get:function getLen(){getCalls++;return 0;}};Object.defineProperty(TypedArray.prototype,'length',desc);testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([5,1,2]));getCalls=0;Object.defineProperty(TA.prototype,'length',desc);Object.defineProperty(sample,'length',desc);var result=sample.sort();assert.sameValue(getCalls,0);assert(compareArray(result,sample),'self');},null,['passthrough']);" = true := by kernel_rfl
theorem missingReset : probe .sort "var getCalls=0;var desc={get:function getLen(){getCalls++;return 0;}};Object.defineProperty(TypedArray.prototype,'length',desc);testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([5,1,2]));Object.defineProperty(TA.prototype,'length',desc);Object.defineProperty(sample,'length',desc);var result=sample.sort();assert.sameValue(getCalls,0);assert(compareArray(result,sample),'self');},null,['passthrough']);" = false := by kernel_rfl
theorem wrongMethod : probe .reverse "var getCalls=0;var desc={get:function getLen(){getCalls++;return 0;}};Object.defineProperty(TypedArray.prototype,'length',desc);testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([5n,2n]));Object.defineProperty(TA.prototype,'length',desc);Object.defineProperty(sample,'length',desc);sample.sort();assert.sameValue(getCalls,0);},null,['passthrough']);" = false := by kernel_rfl
theorem readBefore : probe .reverse "var getCalls=0;var desc={get:function getLen(){getCalls++;return 0;}};Object.defineProperty(TypedArray.prototype,'length',desc);testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([5n,2n]));Object.defineProperty(TA.prototype,'length',desc);Object.defineProperty(sample,'length',desc);sample.reverse();assert.sameValue(getCalls,1);},null,['passthrough']);" = false := by kernel_rfl
theorem wrongLine : probe .sort "var getCalls=0;var desc={get:function getLen(){getCalls++;return\n0;}};Object.defineProperty(TypedArray.prototype,'length',desc);testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([5,1,2]));getCalls=0;Object.defineProperty(TA.prototype,'length',desc);Object.defineProperty(sample,'length',desc);var result=sample.sort();assert.sameValue(getCalls,0);assert(compareArray(result,sample),'self');},null,['passthrough']);" = false := by kernel_rfl
theorem different : probe .sort "var getCalls=0;var desc={get:function getLen(){getCalls++;return 0;}};Object.defineProperty(TypedArray.prototype,'length',desc);testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([5,1,2]));getCalls=0;Object.defineProperty(TA.prototype,'length',desc);Object.defineProperty(sample,'length',desc);var result=sample.sort();assert.sameValue(getCalls,0);assert(compareArray(sample,result),'self');},null,['passthrough']);" = false := by kernel_rfl



#print axioms JsProof.Test262.TypedInPlaceLength.hidden
#print axioms JsProof.Test262.TypedInPlaceLength.postReads
#print axioms JsProof.Test262.TypedInPlaceLength.missingReset
#print axioms JsProof.Test262.TypedInPlaceLength.wrongMethod
#print axioms JsProof.Test262.TypedInPlaceLength.readBefore
#print axioms JsProof.Test262.TypedInPlaceLength.wrongLine
#print axioms JsProof.Test262.TypedInPlaceLength.different
end JsProof.Test262.TypedInPlaceLength
