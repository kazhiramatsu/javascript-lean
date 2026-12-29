import Test262TypedAnswerBool
import Test262Reflexivity

/-!
Independent probes for callback count, symbol conversion, and unshift arity.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedAnswerBool
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 4096

#print axioms JsProof.Objects.ArrayEnds.Unchanged.rewrites
#print axioms JsProof.Objects.ArrayEnds.Unchanged.returns
#print axioms JsProof.Test262.TypedAnswerBool.verified
#print axioms JsProof.Test262.TypedAnswerBool.passBoth

def probe (s : String) := match lexAll s with
  | .ok ts => (parse ts).any verify
  | _ => false

theorem second : probe "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg(5));[null,-0].forEach(function(val){var called=0;var result=sample.every(function(){called++;if(called===1){return true;}return val;});assert.sameValue(called,2,'count='+val);assert.sameValue(result,false,'answer='+val);});});" = true := by kernel_rfl
theorem explicitSymbol : probe "var s=Symbol('1');testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg(4));[s,{},[],0.1].forEach(function(val){var called=0;var result=sample.some(function(){called++;if(called==1){return false;}return val;});assert.sameValue(called,2);var msg='found'+(val===s?'s':val);assert.sameValue(result,true,msg);});});" = true := by kernel_rfl
theorem noItem : probe "testWithTypedArrayConstructors(function(TA,makeCtorArg){var called=0;var values=[Symbol('1'),-Infinity,0.1];var sample=new TA(makeCtorArg(values.length));var result=sample.every(function(){called++;return values.unshift();});assert.sameValue(called,sample.length);assert.sameValue(result,true);});" = true := by kernel_rfl
theorem allFalse : probe "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg(4));[NaN,undefined].forEach(function(val){var called=0;var result=sample.some(function(){called++;return val;});assert.sameValue(called,4);assert.sameValue(result,false,'answer='+val);});});" = true := by kernel_rfl
theorem wrong : probe "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg(5));[null,-0].forEach(function(val){var called=0;var result=sample.every(function(){called++;if(called===1){return true;}return val;});assert.sameValue(called,3,'count='+val);assert.sameValue(result,false,'answer='+val);});});" = false := by kernel_rfl
theorem shift : probe "testWithTypedArrayConstructors(function(TA,makeCtorArg){var called=0;var values=[Symbol('1'),-Infinity,0.1];var sample=new TA(makeCtorArg(values.length));var result=sample.every(function(){called++;return values.unshift(1);});assert.sameValue(called,sample.length);assert.sameValue(result,true);});" = false := by kernel_rfl
theorem wrongSymbol : probe "var s=Symbol('1');testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg(4));[s,{},[],0.1].forEach(function(val){var called=0;var result=sample.some(function(){called++;if(called==1){return false;}return val;});assert.sameValue(called,2);var msg='found'+(val!==s?'s':val);assert.sameValue(result,true,msg);});});" = false := by kernel_rfl



#print axioms JsProof.Test262.TypedAnswerBool.second
#print axioms JsProof.Test262.TypedAnswerBool.explicitSymbol
#print axioms JsProof.Test262.TypedAnswerBool.noItem
#print axioms JsProof.Test262.TypedAnswerBool.allFalse
#print axioms JsProof.Test262.TypedAnswerBool.wrong
#print axioms JsProof.Test262.TypedAnswerBool.shift
#print axioms JsProof.Test262.TypedAnswerBool.wrongSymbol
end JsProof.Test262.TypedAnswerBool
