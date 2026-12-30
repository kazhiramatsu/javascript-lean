import Test262SmStrictSyntax
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.SmStrictSyntax.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved

example : invoke (fun r => if r.test.detects then some false else none)
    ⟨[48],.parse,some .failed⟩ = some false := by kernel_rfl
example : Negative.Targets.invalid true Operator.plusAssign.use (lhs 117) = true := by kernel_rfl

example : inspect "assert.sameValue(testLenientAndStrict(\"(((eval)))++\",parsesSuccessfully,parseRaisesException(SyntaxError)),true);" = some true := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"--(arguments)\",parsesSuccessfully,parseRaisesException(SyntaxError)),true);" = some true := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"++((eval))\",parsesSuccessfully,parseRaisesException(SyntaxError)),true);" = some true := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"(arguments)--;\",parsesSuccessfully,parseRaisesException(SyntaxError)),true);" = some true := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"eval+=1;\",parsesSuccessfully,parseRaisesException(SyntaxError)),true);" = some true := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"try { } catch([arguments]) { }\",parsesSuccessfully,parseRaisesException(SyntaxError)),true);" = some true := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"for(let {x:arguments} in [])break\",parsesSuccessfully,parseRaisesException(SyntaxError)),true);" = some true := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"var x, arguments\",parsesSuccessfully,parseRaisesException(SyntaxError)),true);" = some true := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"const eval=undefined\",parsesSuccessfully,parseRaisesException(SyntaxError)),true);" = some true := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"let eval\",parsesSuccessfully,parseRaisesException(SyntaxError)),true);" = some true := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"((eval))=1\",parsesSuccessfully,parseRaisesException(SyntaxError)),true);" = some true := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"x++\",parsesSuccessfully,parseRaisesException(SyntaxError)),true);" = some false := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"arguments--+\",parsesSuccessfully,parseRaisesException(SyntaxError)),true);" = some false := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"eval/*\\n*/++\",parsesSuccessfully,parseRaisesException(SyntaxError)),true);" = some false := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"- -eval\",parsesSuccessfully,parseRaisesException(SyntaxError)),true);" = some false := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"(eval)=1;foo()\",parsesSuccessfully,parseRaisesException(SyntaxError)),true);" = some false := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"try{}catch(x){}\",parsesSuccessfully,parseRaisesException(SyntaxError)),true);" = some false := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"for(let {x:x} in [])break;\",parsesSuccessfully,parseRaisesException(SyntaxError)),true);" = some false := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"const arguments;\",parsesSuccessfully,parseRaisesException(SyntaxError)),true);" = some false := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"arguments=\",parsesSuccessfully,parseRaisesException(SyntaxError)),true);" = some false := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"'use strict';eval=1;\",parsesSuccessfully,parseRaisesException(SyntaxError)),true);" = some false := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"(((eval)))++\",parsesSuccessfully,parsesSuccessfully),true);" = some false := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"(((eval)))++\",parsesSuccessfully,parseRaisesException(ReferenceError)),true);" = none := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"(((eval)))++\",parsesSuccessfully,parseRaisesException(SyntaxError)),true);;" = none := by kernel_rfl
example : inspect "" = some false := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"(((eval)))++\",parsesSuccessfully,parseRaisesException(SyntaxError)),false);" = none := by kernel_rfl

end JsProof.Test262.SmStrictSyntax.Tests

#print axioms JsProof.Test262.SmStrictSyntax.decrement
#print axioms JsProof.Test262.SmStrictSyntax.read
#print axioms JsProof.Test262.SmStrictSyntax.tokens
#print axioms JsProof.Test262.SmStrictSyntax.Spelled
#print axioms JsProof.Test262.SmStrictSyntax.spelled
#print axioms JsProof.Test262.SmStrictSyntax.Probe
#print axioms JsProof.Test262.SmStrictSyntax.Probe.evaluates
#print axioms JsProof.Test262.SmStrictSyntax.Row
#print axioms JsProof.Test262.SmStrictSyntax.Program
#print axioms JsProof.Test262.SmStrictSyntax.directive
#print axioms JsProof.Test262.SmStrictSyntax.probe
#print axioms JsProof.Test262.SmStrictSyntax.call
#print axioms JsProof.Test262.SmStrictSyntax.rows
#print axioms JsProof.Test262.SmStrictSyntax.parse
#print axioms JsProof.Test262.SmStrictSyntax.Request
#print axioms JsProof.Test262.SmStrictSyntax.Row.requests
#print axioms JsProof.Test262.SmStrictSyntax.Oracle
#print axioms JsProof.Test262.SmStrictSyntax.invoke
#print axioms JsProof.Test262.SmStrictSyntax.shortCircuit
#print axioms JsProof.Test262.SmStrictSyntax.invoke_iff
#print axioms JsProof.Test262.SmStrictSyntax.accept
#print axioms JsProof.Test262.SmStrictSyntax.accept_iff
#print axioms JsProof.Test262.SmStrictSyntax.Id
#print axioms JsProof.Test262.SmStrictSyntax.Id.name
#print axioms JsProof.Test262.SmStrictSyntax.Id.binding
#print axioms JsProof.Test262.SmStrictSyntax.binding_iff
#print axioms JsProof.Test262.SmStrictSyntax.Operator
#print axioms JsProof.Test262.SmStrictSyntax.Operator.use
#print axioms JsProof.Test262.SmStrictSyntax.lhs
#print axioms JsProof.Test262.SmStrictSyntax.write_error
#print axioms JsProof.Test262.SmStrictSyntax.write_iff
#print axioms JsProof.Test262.SmStrictSyntax.Pattern
#print axioms JsProof.Test262.SmStrictSyntax.Binding
#print axioms JsProof.Test262.SmStrictSyntax.Target
#print axioms JsProof.Test262.SmStrictSyntax.Target.Legal
#print axioms JsProof.Test262.SmStrictSyntax.Target.rejected
#print axioms JsProof.Test262.SmStrictSyntax.Target.legal_iff
#print axioms JsProof.Test262.SmStrictSyntax.Target.rejected_iff
#print axioms JsProof.Test262.SmStrictSyntax.id
#print axioms JsProof.Test262.SmStrictSyntax.pattern
#print axioms JsProof.Test262.SmStrictSyntax.grouped
#print axioms JsProof.Test262.SmStrictSyntax.update
#print axioms JsProof.Test262.SmStrictSyntax.writeForm
#print axioms JsProof.Test262.SmStrictSyntax.readTarget
#print axioms JsProof.Test262.SmStrictSyntax.Store
#print axioms JsProof.Test262.SmStrictSyntax.prototype
#print axioms JsProof.Test262.SmStrictSyntax.ctor
#print axioms JsProof.Test262.SmStrictSyntax.initial
#print axioms JsProof.Test262.SmStrictSyntax.Ready
#print axioms JsProof.Test262.SmStrictSyntax.ready
#print axioms JsProof.Test262.SmStrictSyntax.calls
#print axioms JsProof.Test262.SmStrictSyntax.parent
#print axioms JsProof.Test262.SmStrictSyntax.errorObj
#print axioms JsProof.Test262.SmStrictSyntax.next
#print axioms JsProof.Test262.SmStrictSyntax.Caught
#print axioms JsProof.Test262.SmStrictSyntax.Ready.after
#print axioms JsProof.Test262.SmStrictSyntax.Ready.caught
#print axioms JsProof.Test262.SmStrictSyntax.Probe.detects
#print axioms JsProof.Test262.SmStrictSyntax.Effect
#print axioms JsProof.Test262.SmStrictSyntax.Steps
#print axioms JsProof.Test262.SmStrictSyntax.steps
#print axioms JsProof.Test262.SmStrictSyntax.Steps.each
#print axioms JsProof.Test262.SmStrictSyntax.count
#print axioms JsProof.Test262.SmStrictSyntax.Steps.post
#print axioms JsProof.Test262.SmStrictSyntax.requested
#print axioms JsProof.Test262.SmStrictSyntax.checkAll
#print axioms JsProof.Test262.SmStrictSyntax.Verified
#print axioms JsProof.Test262.SmStrictSyntax.all_iff
#print axioms JsProof.Test262.SmStrictSyntax.verified_iff
#print axioms JsProof.Test262.SmStrictSyntax.Shape
#print axioms JsProof.Test262.SmStrictSyntax.flag
#print axioms JsProof.Test262.SmStrictSyntax.mode
#print axioms JsProof.Test262.SmStrictSyntax.strict_iff
#print axioms JsProof.Test262.SmStrictSyntax.prologue
#print axioms JsProof.Test262.SmStrictSyntax.block
#print axioms JsProof.Test262.SmStrictSyntax.identity
#print axioms JsProof.Test262.SmStrictSyntax.prepared
#print axioms JsProof.Test262.SmStrictSyntax.analyze
#print axioms JsProof.Test262.SmStrictSyntax.Decoded
#print axioms JsProof.Test262.SmStrictSyntax.decoded_iff
#print axioms JsProof.Test262.SmStrictSyntax.compiled
#print axioms JsProof.Test262.SmStrictSyntax.Recognized
#print axioms JsProof.Test262.SmStrictSyntax.bool_iff
#print axioms JsProof.Test262.SmStrictSyntax.recognized_iff
#print axioms JsProof.Test262.SmStrictSyntax.lex
#print axioms JsProof.Test262.SmStrictSyntax.scheme
#print axioms JsProof.Test262.SmStrictSyntax.piece
#print axioms JsProof.Test262.SmStrictSyntax.Rule
#print axioms JsProof.Test262.SmStrictSyntax.instanceOf
#print axioms JsProof.Test262.SmStrictSyntax.Rule.permitted
#print axioms JsProof.Test262.SmStrictSyntax.Rule.invalid
#print axioms JsProof.Test262.SmStrictSyntax.invalid_iff
#print axioms JsProof.Test262.SmStrictSyntax.approved
#print axioms JsProof.Test262.SmStrictSyntax.Runs
#print axioms JsProof.Test262.SmStrictSyntax.approved_iff
#print axioms JsProof.Test262.SmStrictSyntax.Pass
#print axioms JsProof.Test262.SmStrictSyntax.verified
#print axioms JsProof.Test262.SmStrictSyntax.Pass.replay
#print axioms JsProof.Test262.SmStrictSyntax.Pass.requests
