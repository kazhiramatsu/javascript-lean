import Test262HarnessConstruct
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.HarnessConstruct.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved

example : inspect "assert.sameValue(typeof isConstructor,'function');assert.throws(Test262Error,()=>isConstructor(null),'x');assert.sameValue(isConstructor(function*(){}),false);assert.sameValue(isConstructor(Array),true);assert.sameValue(isConstructor(Array.prototype.map),false);" = some true := by kernel_rfl
example : inspect "assert.sameValue(typeof isConstructor,'function');assert.throws(Test262Error,()=>isConstructor(null),'x');assert.sameValue(isConstructor(function*(){}),false);assert.sameValue(isConstructor(Array),false);assert.sameValue(isConstructor(Array.prototype.map),false);" = some false := by kernel_rfl
example : inspect "assert.sameValue(typeof isConstructor,'function');assert.throws(Test262Error,()\n=>isConstructor(null),'x');assert.sameValue(isConstructor(function*(){}),false);assert.sameValue(isConstructor(Array),true);assert.sameValue(isConstructor(Array.prototype.map),false);" = none := by kernel_rfl
example : inspect "assert.sameValue(typeof isConstructor,'function');assert.throws(Test262Error,()=>isConstructor(null),'x');assert.sameValue(isConstructor(function(){}),false);assert.sameValue(isConstructor(Array),true);assert.sameValue(isConstructor(Array.prototype.map),false);" = some false := by kernel_rfl
example : inspect "assert.sameValue(typeof isConstructor,'function');assert.throws(Test262Error,()=>isConstructor(function(){}),'x');assert.sameValue(isConstructor(function*(){}),false);assert.sameValue(isConstructor(Array),true);assert.sameValue(isConstructor(Array.prototype.map),false);" = none := by kernel_rfl
example : inspect "assert.sameValue(typeof isConstructor,'function');assert.throws(Test262Error,()=>isConstructor(null),'x');assert.sameValue(isConstructor(()=>{}),false);assert.sameValue(isConstructor(Array),true);assert.sameValue(isConstructor(Array.prototype.map),false);" = some true := by kernel_rfl
example : inspect "assert.sameValue(typeof isConstructor,'function');assert.throws(Test262Error,()=>isConstructor(null),'x');assert.sameValue(isConstructor(()\n=>{}),false);assert.sameValue(isConstructor(Array),true);assert.sameValue(isConstructor(Array.prototype.map),false);" = none := by kernel_rfl
example : inspect "assert.sameValue(typeof isConstructor,'function');assert.throws(TypeError,()=>isConstructor(null),'x');assert.sameValue(isConstructor(function*(){}),false);assert.sameValue(isConstructor(Array),true);assert.sameValue(isConstructor(Array.prototype.map),false);" = none := by kernel_rfl
example : inspect "assert.sameValue(typeof isConstructor,'function');" = some false := by kernel_rfl
example : inspect "assert.sameValue(typeof isConstructor,'function');assert.throws(Test262Error,()=>isConstructor(1),'');assert.sameValue(isConstructor(function(){}),true);" = some true := by kernel_rfl

end JsProof.Test262.HarnessConstruct.Tests

#print axioms JsProof.Test262.HarnessConstruct.lex
#print axioms JsProof.Test262.HarnessConstruct.NonFunction
#print axioms JsProof.Test262.HarnessConstruct.NonFunction.value
#print axioms JsProof.Test262.HarnessConstruct.not_callable
#print axioms JsProof.Test262.HarnessConstruct.diagnostic
#print axioms JsProof.Test262.HarnessConstruct.handler
#print axioms JsProof.Test262.HarnessConstruct.Caught
#print axioms JsProof.Test262.HarnessConstruct.throws_early
#print axioms JsProof.Test262.HarnessConstruct.Candidate
#print axioms JsProof.Test262.HarnessConstruct.capability
#print axioms JsProof.Test262.HarnessConstruct.Constructible
#print axioms JsProof.Test262.HarnessConstruct.capability_iff
#print axioms JsProof.Test262.HarnessConstruct.base
#print axioms JsProof.Test262.HarnessConstruct.map_path
#print axioms JsProof.Test262.HarnessConstruct.Tested
#print axioms JsProof.Test262.HarnessConstruct.tested
#print axioms JsProof.Test262.HarnessConstruct.helper_iff
#print axioms JsProof.Test262.HarnessConstruct.Assertion
#print axioms JsProof.Test262.HarnessConstruct.Program
#print axioms JsProof.Test262.HarnessConstruct.Decode.input
#print axioms JsProof.Test262.HarnessConstruct.Decode.value
#print axioms JsProof.Test262.HarnessConstruct.Decode.assertion
#print axioms JsProof.Test262.HarnessConstruct.Decode.rest
#print axioms JsProof.Test262.HarnessConstruct.parse
#print axioms JsProof.Test262.HarnessConstruct.check
#print axioms JsProof.Test262.HarnessConstruct.Applied
#print axioms JsProof.Test262.HarnessConstruct.check_iff
#print axioms JsProof.Test262.HarnessConstruct.Trace
#print axioms JsProof.Test262.HarnessConstruct.trace_iff
#print axioms JsProof.Test262.HarnessConstruct.approved
#print axioms JsProof.Test262.HarnessConstruct.Runs
#print axioms JsProof.Test262.HarnessConstruct.approved_iff
#print axioms JsProof.Test262.HarnessConstruct.Pass
#print axioms JsProof.Test262.HarnessConstruct.verified
#print axioms JsProof.Test262.HarnessConstruct.Pass.replay
