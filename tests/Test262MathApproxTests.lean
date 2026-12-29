import Test262MathApprox
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.MathApprox.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved

example : MathSpecial.eval .log .negZero = some .negInfinity := by kernel_rfl
example : MathSpecial.eval .log (.ofNat 1) = some .posZero := by kernel_rfl
example : MathSpecial.eval .log (.ofNat 100) = none := by kernel_rfl
example : reference (.reciprocal 2 2147483648) = .posZero := by kernel_rfl
example : nearby (.reciprocal 2 2147483648) = Number.fromMagnitude false 1 := by kernel_rfl
example : reference (.logarithm .ten (.ofNat 1000)) = .ofNat 3 := by kernel_rfl

example : inspect "assert.sameValue(Math.hypot(5,12),13,\"13\");" = some true := by kernel_rfl
example : inspect "assert.sameValue(Math.log10(-0),Number.NEGATIVE_INFINITY,\"zero\"); assert.sameValue(Math.log10(NaN),Number.NaN,\"nan\"); assert.sameValue(Math.log10(100.00),2,\"two\");" = some true := by kernel_rfl
example : inspect "assert.sameValue(Math.log2(undefined),NaN,\"a\");assert.sameValue(Math.log2(-0.9),NaN,\"b\");assert.sameValue(Math.log2(null),-Infinity,\"c\");assert.sameValue(Math.log2(Number.POSITIVE_INFINITY),Infinity,\"d\");assert.sameValue(Math.log2(8.00),3,\"e\");" = some true := by kernel_rfl
example : inspect "const INT32_MIN=-2147483648;assert.sameValue(Math.pow(2,INT32_MIN),+0.0,\"tiny\"+\" power\");assert.sameValue(Math.pow(1,INT32_MIN),1,\"unity\");" = some true := by kernel_rfl
example : inspect "assert.sameValue(Math.hypot(5,12),14,\"13\");" = some false := by kernel_rfl
example : inspect "assert.sameValue(Math.log10(-0),Number.NEGATIVE_INFINITY,\"zero\"); assert.sameValue(Math.log10(NaN),Number.NaN,\"nan\"); assert.sameValue(Math.log10(100.00),1,\"two\");" = some false := by kernel_rfl
example : inspect "assert.sameValue(Math.log2(undefined),NaN,\"a\");assert.sameValue(Math.log2(-0.9),NaN,\"b\");assert.sameValue(Math.log2(null),NaN,\"c\");assert.sameValue(Math.log2(Number.POSITIVE_INFINITY),Infinity,\"d\");assert.sameValue(Math.log2(8.00),3,\"e\");" = some false := by kernel_rfl
example : inspect "const INT32_MIN=-2147483648;assert.sameValue(Math.pow(2,INT32_MIN),-0.0,\"tiny\"+\" power\");assert.sameValue(Math.pow(1,INT32_MIN),1,\"unity\");" = some false := by kernel_rfl
example : inspect "assert.sameValue(Math.pow(2,INT32_MIN),+0.0,\"tiny\"+\" power\");assert.sameValue(Math.pow(1,INT32_MIN),1,\"unity\");" = none := by kernel_rfl
example : inspect "const INT32_MIN=-2147483647;assert.sameValue(Math.pow(2,INT32_MIN),+0.0,\"tiny\"+\" power\");assert.sameValue(Math.pow(1,INT32_MIN),1,\"unity\");" = none := by kernel_rfl
example : inspect "const INT32_MIN=-2147483648;assert.sameValue(Math.pow(2,INT32_MIN),+0.0,\"tiny\"+\" power\");assert.sameValue(Math.pow(1,INT32_MIN),1,\"unity\");f();" = none := by kernel_rfl
example : inspect "assert.sameValue(Math.log2(1),0,\"exact special case only\");" = some false := by kernel_rfl

end JsProof.Test262.MathApprox.Tests

#print axioms JsProof.Test262.MathApprox.Base
#print axioms JsProof.Test262.MathApprox.Base.value
#print axioms JsProof.Test262.MathApprox.Query
#print axioms JsProof.Test262.MathApprox.Policy
#print axioms JsProof.Test262.MathApprox.Encodes
#print axioms JsProof.Test262.MathApprox.Ideal
#print axioms JsProof.Test262.MathApprox.power_two
#print axioms JsProof.Test262.MathApprox.power_one
#print axioms JsProof.Test262.MathApprox.logCandidate
#print axioms JsProof.Test262.MathApprox.log_candidate
#print axioms JsProof.Test262.MathApprox.candidate
#print axioms JsProof.Test262.MathApprox.candidate_ideal
#print axioms JsProof.Test262.MathApprox.Argument
#print axioms JsProof.Test262.MathApprox.Argument.number
#print axioms JsProof.Test262.MathApprox.Invocation
#print axioms JsProof.Test262.MathApprox.Route
#print axioms JsProof.Test262.MathApprox.Invocation.route
#print axioms JsProof.Test262.MathApprox.Invocation.answer
#print axioms JsProof.Test262.MathApprox.log_fixed
#print axioms JsProof.Test262.MathApprox.log_branch
#print axioms JsProof.Test262.MathApprox.reference
#print axioms JsProof.Test262.MathApprox.increment
#print axioms JsProof.Test262.MathApprox.nearby
#print axioms JsProof.Test262.MathApprox.available
#print axioms JsProof.Test262.MathApprox.Adjacent
#print axioms JsProof.Test262.MathApprox.adjacent
#print axioms JsProof.Test262.MathApprox.Adjacent.different
#print axioms JsProof.Test262.MathApprox.Assertion
#print axioms JsProof.Test262.MathApprox.Assertion.check
#print axioms JsProof.Test262.MathApprox.Assertion.Rationale
#print axioms JsProof.Test262.MathApprox.Assertion.check_iff
#print axioms JsProof.Test262.MathApprox.Program
#print axioms JsProof.Test262.MathApprox.Assertion.requested
#print axioms JsProof.Test262.MathApprox.Assertion.Passes
#print axioms JsProof.Test262.MathApprox.Assertion.Agrees
#print axioms JsProof.Test262.MathApprox.Assertion.ideal
#print axioms JsProof.Test262.MathApprox.Assertion.agreement
#print axioms JsProof.Test262.MathApprox.Executes
#print axioms JsProof.Test262.MathApprox.Fails
#print axioms JsProof.Test262.MathApprox.Fails.not_executed
#print axioms JsProof.Test262.MathApprox.Agrees
#print axioms JsProof.Test262.MathApprox.executed_iff
#print axioms JsProof.Test262.MathApprox.breaks
#print axioms JsProof.Test262.MathApprox.approved
#print axioms JsProof.Test262.MathApprox.Runs
#print axioms JsProof.Test262.MathApprox.all_iff
#print axioms JsProof.Test262.MathApprox.approved_iff
#print axioms JsProof.Test262.MathApprox.Tokens
#print axioms JsProof.Test262.MathApprox.lex
#print axioms JsProof.Test262.MathApprox.value
#print axioms JsProof.Test262.MathApprox.argument
#print axioms JsProof.Test262.MathApprox.logCall
#print axioms JsProof.Test262.MathApprox.invocation
#print axioms JsProof.Test262.MathApprox.message
#print axioms JsProof.Test262.MathApprox.one
#print axioms JsProof.Test262.MathApprox.sequence
#print axioms JsProof.Test262.MathApprox.parse
#print axioms JsProof.Test262.MathApprox.Pass
#print axioms JsProof.Test262.MathApprox.verified
#print axioms JsProof.Test262.MathApprox.Pass.replay
#print axioms JsProof.Test262.MathApprox.Encodes.negative
#print axioms JsProof.Test262.MathApprox.Ideal.power_input
#print axioms JsProof.Test262.MathApprox.Pass.conditional
