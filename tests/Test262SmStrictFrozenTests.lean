import Test262SmStrictFrozen
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.SmStrictFrozen.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved

example : inspect "var hits=4;var p={toString:function(){hits++;return \"noconfig\";}};assert.sameValue(testLenientAndStrict('var o=Object.freeze({noconfig:\"test\"});delete o[p]',returns(false),raisesException(TypeError)),true);assert.sameValue(hits,6);" = some true := by kernel_rfl
example : inspect "var hits=4;var p={toString:function(){hits++;return \"noconfig\";}};assert.sameValue(testLenientAndStrict('var o=Object.freeze({noconfig:\"test\"});delete o[p]',returns(false),raisesException(TypeError)),true);assert.sameValue(hits,5);" = some false := by kernel_rfl
example : inspect "var hits=4;var p={toString:function(){hits++;return \"noconfig\";}};assert.sameValue(testLenientAndStrict('var o=Object.freeze({noconfig:\"test\"});delete o[p]',returns(false),raisesException(TypeError)),true);assert.sameValue(hits,7);" = some false := by kernel_rfl
example : inspect "var hits=0;var p={toString:function(){hits++;return \"noconfig\";}};assert.sameValue(testLenientAndStrict('var o=Object.freeze({noconfig:\"test\"});delete o[p]',returns(false),raisesException(TypeError)),true);assert.sameValue(hits,2);" = some true := by kernel_rfl
example : inspect "var hits=4;var p={toString:function(){hits++;return \"free\";}};assert.sameValue(testLenientAndStrict('var o=Object.freeze({noconfig:\"test\"});delete o[p]',returns(false),raisesException(TypeError)),true);assert.sameValue(hits,6);" = some false := by kernel_rfl
example : inspect "var hits=4;var p={toString:function(){hits++;return \"noconfig\";}};assert.sameValue(testLenientAndStrict('var o=Object.freeze({noconfig:\"test\"});delete o.p',returns(false),raisesException(TypeError)),true);assert.sameValue(hits,6);" = some false := by kernel_rfl
example : inspect "var hits=4;var p={toString:function(){hits++;return \"noconfig\";}};assert.sameValue(testLenientAndStrict('var o=Object.seal({noconfig:\"test\"});delete o[p]',returns(false),raisesException(TypeError)),true);assert.sameValue(hits,6);" = some false := by kernel_rfl
example : inspect "var hits=4;var p={toString:function(){hits++;return \"noconfig\";}};assert.sameValue(testLenientAndStrict('var o=Object.freeze({noconfig:\"test\"});delete o[p]',returns(true),raisesException(TypeError)),true);assert.sameValue(hits,6);" = some false := by kernel_rfl
example : inspect "var hits=4;var p={toString:function(){hits++;return \"noconfig\";}};assert.sameValue(testLenientAndStrict('var o=Object.freeze({noconfig:\"test\"});delete o[p]',returns(false),returns(false)),true);assert.sameValue(hits,6);" = some false := by kernel_rfl
example : inspect "var hits=4;var p={toString:function(){hits\n++;return \"noconfig\";}};assert.sameValue(testLenientAndStrict('var o=Object.freeze({noconfig:\"test\"});delete o[p]',returns(false),raisesException(TypeError)),true);assert.sameValue(hits,6);" = none := by kernel_rfl
example : inspect "var hits=4;var p={toString:function(){return \"noconfig\";}};assert.sameValue(testLenientAndStrict('var o=Object.freeze({noconfig:\"test\"});delete o[p]',returns(false),raisesException(TypeError)),true);assert.sameValue(hits,6);" = none := by kernel_rfl
example : inspect "var hits=4;var p={toString:function(){hits++;return\n\"noconfig\";}};assert.sameValue(testLenientAndStrict('var o=Object.freeze({noconfig:\"test\"});delete o[p]',returns(false),raisesException(TypeError)),true);assert.sameValue(hits,6);" = none := by kernel_rfl
example : inspect "var hits=4;var p={valueOf:function(){hits++;return \"noconfig\";}};assert.sameValue(testLenientAndStrict('var o=Object.freeze({noconfig:\"test\"});delete o[p]',returns(false),raisesException(TypeError)),true);assert.sameValue(hits,6);" = none := by kernel_rfl
example : inspect "var hits=4;var p={toString:function(){hits++;return \"noconfig\";}};assert.sameValue(testLenientAndStrict('var o=Object.freeze({noconfig:\"test\"});delete o[p]',returns(false),raisesException(TypeError)),true);assert.sameValue(hits,6);hits++;" = none := by kernel_rfl

end JsProof.Test262.SmStrictFrozen.Tests

#print axioms JsProof.Test262.SmStrictFrozen.Program
#print axioms JsProof.Test262.SmStrictFrozen.lex
#print axioms JsProof.Test262.SmStrictFrozen.parse
#print axioms JsProof.Test262.SmStrictFrozen.Query
#print axioms JsProof.Test262.SmStrictFrozen.shape
#print axioms JsProof.Test262.SmStrictFrozen.g
#print axioms JsProof.Test262.SmStrictFrozen.pId
#print axioms JsProof.Test262.SmStrictFrozen.f
#print axioms JsProof.Test262.SmStrictFrozen.sym
#print axioms JsProof.Test262.SmStrictFrozen.field
#print axioms JsProof.Test262.SmStrictFrozen.initial
#print axioms JsProof.Test262.SmStrictFrozen.literal
#print axioms JsProof.Test262.SmStrictFrozen.frozen
#print axioms JsProof.Test262.SmStrictFrozen.enter
#print axioms JsProof.Test262.SmStrictFrozen.created
#print axioms JsProof.Test262.SmStrictFrozen.lookup
#print axioms JsProof.Test262.SmStrictFrozen.fetched
#print axioms JsProof.Test262.SmStrictFrozen.context
#print axioms JsProof.Test262.SmStrictFrozen.action
#print axioms JsProof.Test262.SmStrictFrozen.post
#print axioms JsProof.Test262.SmStrictFrozen.method
#print axioms JsProof.Test262.SmStrictFrozen.ops
#print axioms JsProof.Test262.SmStrictFrozen.convert
#print axioms JsProof.Test262.SmStrictFrozen.props
#print axioms JsProof.Test262.SmStrictFrozen.hooks
#print axioms JsProof.Test262.SmStrictFrozen.Effects
#print axioms JsProof.Test262.SmStrictFrozen.Effects.once
#print axioms JsProof.Test262.SmStrictFrozen.Effects.incremented
#print axioms JsProof.Test262.SmStrictFrozen.operand
#print axioms JsProof.Test262.SmStrictFrozen.deny
#print axioms JsProof.Test262.SmStrictFrozen.denied
#print axioms JsProof.Test262.SmStrictFrozen.Deleted
#print axioms JsProof.Test262.SmStrictFrozen.Deleted.executed
#print axioms JsProof.Test262.SmStrictFrozen.Deleted.runs
#print axioms JsProof.Test262.SmStrictFrozen.execute
#print axioms JsProof.Test262.SmStrictFrozen.deletion
#print axioms JsProof.Test262.SmStrictFrozen.model
#print axioms JsProof.Test262.SmStrictFrozen.trial
#print axioms JsProof.Test262.SmStrictFrozen.Trial
#print axioms JsProof.Test262.SmStrictFrozen.tested
#print axioms JsProof.Test262.SmStrictFrozen.check
#print axioms JsProof.Test262.SmStrictFrozen.Sequence
#print axioms JsProof.Test262.SmStrictFrozen.sequence
#print axioms JsProof.Test262.SmStrictFrozen.Sequence.observed
#print axioms JsProof.Test262.SmStrictFrozen.approved
#print axioms JsProof.Test262.SmStrictFrozen.Runs
#print axioms JsProof.Test262.SmStrictFrozen.approved_iff
#print axioms JsProof.Test262.SmStrictFrozen.Pass
#print axioms JsProof.Test262.SmStrictFrozen.verified
#print axioms JsProof.Test262.SmStrictFrozen.Pass.replay
