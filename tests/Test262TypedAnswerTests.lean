import Test262TypedAnswer
import Test262Reflexivity

/-!
Independent short-circuit, fold and grammar controls.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedAnswer
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 4096

#print axioms JsProof.Objects.TypedArrays.Callback.quick_eq
#print axioms JsProof.Test262.TypedAnswer.issued
#print axioms JsProof.Test262.TypedAnswer.observed
#print axioms JsProof.Test262.TypedAnswer.done
#print axioms JsProof.Test262.TypedAnswer.verified
#print axioms JsProof.Test262.TypedAnswer.passBoth

def probe (s : String) := match lexAll s with
  | .ok ts => (parse ts).any verify
  | _ => false

theorem early : probe "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([5,8,1]));var called,result;called=0;result=sample.findLast(function(){called++;return true;});assert.sameValue(result,1);assert.sameValue(called,1);called=0;result=sample.findLast(function(val){called++;return val===5;});assert.sameValue(called,3);assert.sameValue(result,5);result=sample.findLast(function(){return {};});assert.sameValue(result,1);result=sample.findLast(function(){return Symbol(\"ok\");});assert.sameValue(result,1);});" = true := by kernel_rfl
theorem miss : probe "testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg(4));var called=0;var result=sample.findIndex(function(){called++;return false;});assert.sameValue(called,4);assert.sameValue(result,-1);result=sample.findIndex(function(){return NaN;});assert.sameValue(result,-1);});" = true := by kernel_rfl
theorem seed : probe "testWithTypedArrayConstructors(function(TA,makeCtorArg){var calls,result;calls=0;result=new TA(makeCtorArg([7,8,9])).reduceRight(function(){calls++;if(calls==2){return 8;}});assert.sameValue(result,8);calls=0;result=new TA(makeCtorArg([5,2])).reduceRight(function(){calls++;if(calls==2){return 3;}},0);assert.sameValue(result,3);});" = true := by kernel_rfl
theorem badCount : probe "testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg(4));var called=0;var result=sample.findIndex(function(){called++;return false;});assert.sameValue(called,1);assert.sameValue(result,-1);result=sample.findIndex(function(){return NaN;});assert.sameValue(result,-1);});" = false := by kernel_rfl
theorem badLast : probe "testWithTypedArrayConstructors(function(TA,makeCtorArg){var calls,result;calls=0;result=new TA(makeCtorArg([7,8,9])).reduceRight(function(){calls++;if(calls==1){return 8;}});assert.sameValue(result,8);calls=0;result=new TA(makeCtorArg([5,2])).reduceRight(function(){calls++;if(calls==2){return 3;}},0);assert.sameValue(result,3);});" = false := by kernel_rfl
theorem line : probe "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([5,8,1]));var called,result;called=0;result=sample.findLast(function(){called++;return\ntrue;});assert.sameValue(result,1);assert.sameValue(called,1);called=0;result=sample.findLast(function(val){called++;return val===5;});assert.sameValue(called,3);assert.sameValue(result,5);result=sample.findLast(function(){return {};});assert.sameValue(result,1);result=sample.findLast(function(){return Symbol(\"ok\");});assert.sameValue(result,1);});" = false := by kernel_rfl



#print axioms JsProof.Test262.TypedAnswer.early
#print axioms JsProof.Test262.TypedAnswer.miss
#print axioms JsProof.Test262.TypedAnswer.seed
#print axioms JsProof.Test262.TypedAnswer.badCount
#print axioms JsProof.Test262.TypedAnswer.badLast
#print axioms JsProof.Test262.TypedAnswer.line
end JsProof.Test262.TypedAnswer
