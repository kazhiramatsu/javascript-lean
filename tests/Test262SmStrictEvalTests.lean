import Test262SmStrictEval
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.SmStrictEval.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved

example : inspect "var code;code=\"eval(\\\"var x=58;typeof x;\\\");\";assert.sameValue(testLenientAndStrict(code,returns(\"number\"),returns(\"number\")),true);" = some true := by kernel_rfl
example : inspect "var code;code=\"eval(\\\"\\\\\\\"use strict\\\\\\\";var x=0;typeof x;\\\");\";assert.sameValue(testLenientAndStrict(code,returns(\"number\"),returns(\"number\")),true);" = some true := by kernel_rfl
example : inspect "var code;code=\"eval(\\\"var x=7;\\\");\"+\"typeof x;\";assert.sameValue(testLenientAndStrict(code,returns(\"number\"),returns(\"undefined\")),true);" = some true := by kernel_rfl
example : inspect "var code;code=\"eval(\\\"\\\\\\\"use strict\\\\\\\";var x=9;\\\");\"+\"typeof x;\";assert.sameValue(testLenientAndStrict(code,returns(\"undefined\"),returns(\"undefined\")),true);" = some true := by kernel_rfl
example : inspect "var code;code=\"eval(\\\"\\\\\\\"use strict\\\\\\\";var x=17;typeof x;\\\");\"+\"typeof x;\";assert.sameValue(testLenientAndStrict(code,returns(\"undefined\"),returns(\"undefined\")),true);" = some true := by kernel_rfl
example : inspect "var code;code=\"function test(){\"+\"eval(\\\"var x=11;\\\");\"+\"return typeof x;}\"+\"test();\";assert.sameValue(testLenientAndStrict(code,returns(\"number\"),returns(\"undefined\")),true);" = some true := by kernel_rfl
example : inspect "var code;code=\"function test(){\"+\"\\\"use strict\\\";\"+\"eval(\\\"var x=12;\\\");\"+\"return typeof x;}\"+\"test();\";assert.sameValue(testLenientAndStrict(code,returns(\"undefined\"),returns(\"undefined\")),true);" = some true := by kernel_rfl
example : inspect "var code;code=\"function test(){\"+\"eval(\\\"\\\\\\\"use strict\\\\\\\";var x=13;\\\");\"+\"return typeof x;}\"+\"test();\";assert.sameValue(testLenientAndStrict(code,returns(\"undefined\"),returns(\"undefined\")),true);" = some true := by kernel_rfl
example : inspect "var code;code=\"eval(\\\"var x=7;\\\");\"+\"typeof x;\";assert.sameValue(testLenientAndStrict(code,returns(\"number\"),returns(\"number\")),true);" = some false := by kernel_rfl
example : inspect "var code;code=\"function test(){\"+\"\\\"use strict\\\";\"+\"eval(\\\"var x=12;\\\");\"+\"return typeof x;}\"+\"test();\";assert.sameValue(testLenientAndStrict(code,returns(\"number\"),returns(\"undefined\")),true);" = some false := by kernel_rfl
example : inspect "var code;code=\"eval(\\\"var z=7;\\\");\"+\"typeof x;\";assert.sameValue(testLenientAndStrict(code,returns(\"number\"),returns(\"undefined\")),true);" = some false := by kernel_rfl
example : inspect "var code;code=\"eval(\\\"var x=7;\\\");\"+\"typeof y;\";assert.sameValue(testLenientAndStrict(code,returns(\"number\"),returns(\"undefined\")),true);" = some false := by kernel_rfl
example : inspect "var code;code=\"function test(){\"+\"eval(\\\"var x=11;\\\");\"+\"return\\ntypeof x;}\"+\"test();\";assert.sameValue(testLenientAndStrict(code,returns(\"number\"),returns(\"undefined\")),true);" = some false := by kernel_rfl
example : inspect "var code;code=\"function test(){\"+\"eval(\\\"var x=11;\\\");\"+\"return typeof x;}\"+\"test();test();\";assert.sameValue(testLenientAndStrict(code,returns(\"number\"),returns(\"undefined\")),true);" = some false := by kernel_rfl
example : inspect "var code;x=\"eval(\\\"var x=7;\\\");\"+\"typeof x;\";assert.sameValue(testLenientAndStrict(code,returns(\"number\"),returns(\"undefined\")),true);" = none := by kernel_rfl
example : inspect "var code;code=\"eval(\\\"\\\\\\\"use strict\\\\\\\";var x=9;\\\");\"+\"typeof x;\";assert.sameValue(testLenientAndStrict(code,returns(\"undefined\"),returns(\"undefined\")),true);0;" = none := by kernel_rfl
example : inspect "var code;" = some false := by kernel_rfl

end JsProof.Test262.SmStrictEval.Tests

#print axioms JsProof.Test262.SmStrictEval.lex
#print axioms JsProof.Test262.SmStrictEval.scheme
#print axioms JsProof.Test262.SmStrictEval.piece
#print axioms JsProof.Test262.SmStrictEval.Program
#print axioms JsProof.Test262.SmStrictEval.wanted
#print axioms JsProof.Test262.SmStrictEval.row
#print axioms JsProof.Test262.SmStrictEval.rows
#print axioms JsProof.Test262.SmStrictEval.parse
#print axioms JsProof.Test262.SmStrictEval.Inner
#print axioms JsProof.Test262.SmStrictEval.inner
#print axioms JsProof.Test262.SmStrictEval.Query
#print axioms JsProof.Test262.SmStrictEval.call
#print axioms JsProof.Test262.SmStrictEval.outer
#print axioms JsProof.Test262.SmStrictEval.Query.caller
#print axioms JsProof.Test262.SmStrictEval.Query.privateEval
#print axioms JsProof.Test262.SmStrictEval.private_iff
#print axioms JsProof.Test262.SmStrictEval.frame
#print axioms JsProof.Test262.SmStrictEval.assigned
#print axioms JsProof.Test262.SmStrictEval.value
#print axioms JsProof.Test262.SmStrictEval.kind
#print axioms JsProof.Test262.SmStrictEval.TypeOf
#print axioms JsProof.Test262.SmStrictEval.Bound
#print axioms JsProof.Test262.SmStrictEval.visible
#print axioms JsProof.Test262.SmStrictEval.isolated
#print axioms JsProof.Test262.SmStrictEval.affects_caller
#print axioms JsProof.Test262.SmStrictEval.complete
#print axioms JsProof.Test262.SmStrictEval.returned
#print axioms JsProof.Test262.SmStrictEval.engine
#print axioms JsProof.Test262.SmStrictEval.ran
#print axioms JsProof.Test262.SmStrictEval.invalid_host
#print axioms JsProof.Test262.SmStrictEval.nested
#print axioms JsProof.Test262.SmStrictEval.answer
#print axioms JsProof.Test262.SmStrictEval.execute
#print axioms JsProof.Test262.SmStrictEval.Meaning
#print axioms JsProof.Test262.SmStrictEval.meaning
#print axioms JsProof.Test262.SmStrictEval.execute_iff
#print axioms JsProof.Test262.SmStrictEval.model
#print axioms JsProof.Test262.SmStrictEval.approved
#print axioms JsProof.Test262.SmStrictEval.Runs
#print axioms JsProof.Test262.SmStrictEval.approved_iff
#print axioms JsProof.Test262.SmStrictEval.Observation
#print axioms JsProof.Test262.SmStrictEval.observed
#print axioms JsProof.Test262.SmStrictEval.Runs.each
#print axioms JsProof.Test262.SmStrictEval.Pass
#print axioms JsProof.Test262.SmStrictEval.verified
#print axioms JsProof.Test262.SmStrictEval.Pass.replay
