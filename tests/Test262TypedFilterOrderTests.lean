import Test262TypedFilterOrder
import Test262Reflexivity

/-!
Independent controls for getter order.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedFilterOrder
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.TypedFilterOrder.counted
#print axioms JsProof.Test262.TypedFilterOrder.selected
#print axioms JsProof.Test262.TypedFilterOrder.setup
#print axioms JsProof.Test262.TypedFilterOrder.premature
#print axioms JsProof.Test262.TypedFilterOrder.produced
#print axioms JsProof.Test262.TypedFilterOrder.verified
#print axioms JsProof.Test262.TypedFilterOrder.passBoth

def probe (s : String) := match lexAll s with
  | .ok ts => (parse ts).any verify
  | _ => false

theorem ctorLookup : probe "testWithTypedArrayConstructors(function(TA,makeCtorArg){var length=3;var sample=new TA(makeCtorArg(length));var calls=0;var before=false;sample.constructor={};Object.defineProperty(sample,'constructor',{get:function(){before=calls===length;}});sample.filter(function(){calls++;});assert.sameValue(calls,3);assert.sameValue(before,true);});" = true := by kernel_rfl
theorem speciesLookup : probe "testWithTypedArrayConstructors(function(TA,makeCtorArg){var length=3;var sample=new TA(makeCtorArg(length));var calls=0;var before=false;sample.constructor={};Object.defineProperty(sample.constructor,Symbol.species,{get:function(){before=calls===length;}});sample.filter(function(){calls++;});assert.sameValue(calls,3);assert.sameValue(before,true);});" = true := by kernel_rfl
theorem wrongCount : probe "testWithTypedArrayConstructors(function(TA,makeCtorArg){var length=3;var sample=new TA(makeCtorArg(length));var calls=0;var before=false;sample.constructor={};Object.defineProperty(sample,'constructor',{get:function(){before=calls===length;}});sample.filter(function(){calls++;});assert.sameValue(calls,2);assert.sameValue(before,true);});" = false := by kernel_rfl
theorem wrongTest : probe "testWithTypedArrayConstructors(function(TA,makeCtorArg){var length=3;var sample=new TA(makeCtorArg(length));var calls=0;var before=false;sample.constructor={};Object.defineProperty(sample.constructor,Symbol.species,{get:function(){before=calls!==length;}});sample.filter(function(){calls++;});assert.sameValue(calls,3);assert.sameValue(before,true);});" = false := by kernel_rfl



#print axioms JsProof.Test262.TypedFilterOrder.ctorLookup
#print axioms JsProof.Test262.TypedFilterOrder.speciesLookup
#print axioms JsProof.Test262.TypedFilterOrder.wrongCount
#print axioms JsProof.Test262.TypedFilterOrder.wrongTest
end JsProof.Test262.TypedFilterOrder
