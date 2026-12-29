import Test262TypedAnswerAny
import Test262Reflexivity

/-!
Independent controls for non-numeric return values.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedAnswerAny
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.TypedAnswerAny.visible
#print axioms JsProof.Test262.TypedAnswerAny.verified
#print axioms JsProof.Test262.TypedAnswerAny.passBoth

def probe (s : String) := match lexAll s with
  | .ok ts => (parse ts).any verify
  | _ => false

theorem mixed : probe "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([9,4]));[[Symbol(''),'id'],[{},'obj'],[0.6,'num']].forEach(function(item){var result;result=sample.reduce(function(){return item[0];});assert.sameValue(result,item[0],item[1]+' one');result=sample.reduce(function(){return item[0];},0);assert.sameValue(result,item[0],item[1]+' two');});});" = true := by kernel_rfl
theorem different : probe "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([9,4]));[[Symbol(''),'id'],[{},'obj'],[0.6,'num']].forEach(function(item){var result;result=sample.reduce(function(){return item[1];});assert.sameValue(result,item[0],item[1]+' one');result=sample.reduce(function(){return item[0];},0);assert.sameValue(result,item[0],item[1]+' two');});});" = false := by kernel_rfl
theorem singleton : probe "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([9]));[[Symbol(''),'id'],[{},'obj'],[0.6,'num']].forEach(function(item){var result;result=sample.reduce(function(){return item[0];});assert.sameValue(result,item[0],item[1]+' one');result=sample.reduce(function(){return item[0];},0);assert.sameValue(result,item[0],item[1]+' two');});});" = false := by kernel_rfl



#print axioms JsProof.Test262.TypedAnswerAny.mixed
#print axioms JsProof.Test262.TypedAnswerAny.different
#print axioms JsProof.Test262.TypedAnswerAny.singleton
end JsProof.Test262.TypedAnswerAny
