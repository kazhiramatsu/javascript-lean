import Test262SmStrictLast
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.SmStrictLast.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved

example : inspect "assert.sameValue(testLenientAndStrict('var r=/Echo/;r.lastIndex=10;r.lastIndex',returns(10),returns(10)),true);assert.sameValue(testLenientAndStrict('var r=/Other/;delete r.lastIndex',returns(false),raisesException(TypeError)),true);" = some true := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict('var r=/Other/;delete r.lastIndex',returns(false),raisesException(TypeError)),true);assert.sameValue(testLenientAndStrict('var r=/Echo/;r.lastIndex=10;r.lastIndex',returns(10),returns(10)),true);" = some true := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict('var r=/Echo/;r.lastIndex=11;r.lastIndex',returns(10),returns(10)),true);" = some false := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict('var r=\"/Echo/\";r.lastIndex=10;r.lastIndex',returns(10),returns(10)),true);" = some false := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict('var r=/Echo/g;r.lastIndex=10;r.lastIndex',returns(10),returns(10)),true);" = some false := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict('var r=//;r.lastIndex=10;r.lastIndex',returns(10),returns(10)),true);" = some false := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict('var r=/* Echo */;r.lastIndex=10;r.lastIndex',returns(10),returns(10)),true);" = some false := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict('var x=/Echo/;r.lastIndex=10;r.lastIndex',returns(10),returns(10)),true);" = some false := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict('var r=/Other/;delete x.lastIndex',returns(false),raisesException(TypeError)),true);" = some false := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict('var r=/Other/;delete r.lastIndex',returns(false),returns(false)),true);" = some false := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict('var r=/Echo/;r.lastIndex',returns(10),returns(10)),true);" = some false := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict('var r=/Echo/;r.lastIndex=-10;r.lastIndex',returns(10),returns(10)),true);" = some false := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict('var r=/x*/;delete r.lastIndex',returns(false),raisesException(TypeError)),true);" = some false := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict('var r=/a|b/;delete r.lastIndex',returns(false),raisesException(TypeError)),true);" = some false := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict('var r=/Echo/;0; //;r.lastIndex=10;r.lastIndex',returns(10),returns(10)),true);" = some false := by kernel_rfl

end JsProof.Test262.SmStrictLast.Tests

#print axioms JsProof.Test262.SmStrictLast.Program
#print axioms JsProof.Test262.SmStrictLast.lex
#print axioms JsProof.Test262.SmStrictLast.rows
#print axioms JsProof.Test262.SmStrictLast.parse
#print axioms JsProof.Test262.SmStrictLast.piece
#print axioms JsProof.Test262.SmStrictLast.tokens
#print axioms JsProof.Test262.SmStrictLast.Action
#print axioms JsProof.Test262.SmStrictLast.Query
#print axioms JsProof.Test262.SmStrictLast.access
#print axioms JsProof.Test262.SmStrictLast.operation
#print axioms JsProof.Test262.SmStrictLast.read
#print axioms JsProof.Test262.SmStrictLast.parsed
#print axioms JsProof.Test262.SmStrictLast.proto
#print axioms JsProof.Test262.SmStrictLast.fresh
#print axioms JsProof.Test262.SmStrictLast.empty
#print axioms JsProof.Test262.SmStrictLast.allocated
#print axioms JsProof.Test262.SmStrictLast.initial
#print axioms JsProof.Test262.SmStrictLast.initialized
#print axioms JsProof.Test262.SmStrictLast.updated
#print axioms JsProof.Test262.SmStrictLast.target
#print axioms JsProof.Test262.SmStrictLast.name
#print axioms JsProof.Test262.SmStrictLast.operand
#print axioms JsProof.Test262.SmStrictLast.assignment
#print axioms JsProof.Test262.SmStrictLast.readBack
#print axioms JsProof.Test262.SmStrictLast.perform
#print axioms JsProof.Test262.SmStrictLast.written
#print axioms JsProof.Test262.SmStrictLast.denial
#print axioms JsProof.Test262.SmStrictLast.undeleted
#print axioms JsProof.Test262.SmStrictLast.result
#print axioms JsProof.Test262.SmStrictLast.exact_result
#print axioms JsProof.Test262.SmStrictLast.model
#print axioms JsProof.Test262.SmStrictLast.approved
#print axioms JsProof.Test262.SmStrictLast.Runs
#print axioms JsProof.Test262.SmStrictLast.approved_iff
#print axioms JsProof.Test262.SmStrictLast.Checked
#print axioms JsProof.Test262.SmStrictLast.checked
#print axioms JsProof.Test262.SmStrictLast.effects
#print axioms JsProof.Test262.SmStrictLast.Pass
#print axioms JsProof.Test262.SmStrictLast.verified
#print axioms JsProof.Test262.SmStrictLast.Pass.replay
