import Test262SimpleFormal
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.SimpleFormal.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved

example : inspect "(function foo(b,a,b,) {});" = some true := by kernel_rfl
example : inspect "(function eval(a,b){});" = some true := by kernel_rfl
example : inspect "(function(a,arguments){ });" = some true := by kernel_rfl
example : inspect "(function arguments(a,){});" = some true := by kernel_rfl
example : inspect "(function foo(a,b,){});" = some false := by kernel_rfl
example : inspect "(function(){});" = some false := by kernel_rfl
example : inspect "(function foo(,){});" = none := by kernel_rfl
example : inspect "(function foo(a,,){});" = none := by kernel_rfl
example : inspect "(function foo(a,a=0){});" = none := by kernel_rfl
example : inspect "(function foo(a,a){'use strict';});" = none := by kernel_rfl
example : inspect "'use strict';(function eval(){});" = none := by kernel_rfl
example : inspect "(function eval(){}());" = none := by kernel_rfl
example : inspect "(function eval(){}); foo();" = none := by kernel_rfl
example : inspect "let exprCallCount=0;let evalValue={};let foo=function (eval) { assert.sameValue(eval,evalValue);exprCallCount += 1;};foo(evalValue);assert.sameValue(exprCallCount,1);" = some true := by kernel_rfl
example : inspect "let exprCallCount=0;let evalValue={};let foo=function (eval) { assert.sameValue(eval,evalValue);exprCallCount += 1;};foo(evalValue);assert.sameValue(exprCallCount,2);" = some false := by kernel_rfl
example : inspect "let exprCallCount=0;let evalValue={};let foo=function (eval) { assert.sameValue(eval,evalValue);exprCallCount += 1;};foo(eval);assert.sameValue(exprCallCount,1);" = none := by kernel_rfl
example : inspect "let exprCallCount=0;let evalValue={};let foo=function (b) { assert.sameValue(eval,evalValue);exprCallCount += 1;};foo(evalValue);assert.sameValue(exprCallCount,1);" = none := by kernel_rfl

end JsProof.Test262.SimpleFormal.Tests

#print axioms JsProof.Test262.SimpleFormal.Head
#print axioms JsProof.Test262.SimpleFormal.lex
#print axioms JsProof.Test262.SimpleFormal.Reader
#print axioms JsProof.Test262.SimpleFormal.allowedWord
#print axioms JsProof.Test262.SimpleFormal.name
#print axioms JsProof.Test262.SimpleFormal.formals
#print axioms JsProof.Test262.SimpleFormal.head
#print axioms JsProof.Test262.SimpleFormal.restricted
#print axioms JsProof.Test262.SimpleFormal.Head.allowed
#print axioms JsProof.Test262.SimpleFormal.Head.Legal
#print axioms JsProof.Test262.SimpleFormal.unmarked
#print axioms JsProof.Test262.SimpleFormal.Head.allowed_iff
#print axioms JsProof.Test262.SimpleFormal.duplicate_forbidden
#print axioms JsProof.Test262.SimpleFormal.restricted_forbidden
#print axioms JsProof.Test262.SimpleFormal.Head.display
#print axioms JsProof.Test262.SimpleFormal.capture
#print axioms JsProof.Test262.SimpleFormal.Scoped
#print axioms JsProof.Test262.SimpleFormal.captured
#print axioms JsProof.Test262.SimpleFormal.Created
#print axioms JsProof.Test262.SimpleFormal.created
#print axioms JsProof.Test262.SimpleFormal.repeated
#print axioms JsProof.Test262.SimpleFormal.goal
#print axioms JsProof.Test262.SimpleFormal.rx
#print axioms JsProof.Test262.SimpleFormal.fn
#print axioms JsProof.Test262.SimpleFormal.obj
#print axioms JsProof.Test262.SimpleFormal.counter
#print axioms JsProof.Test262.SimpleFormal.intrinsic
#print axioms JsProof.Test262.SimpleFormal.host
#print axioms JsProof.Test262.SimpleFormal.initial
#print axioms JsProof.Test262.SimpleFormal.freshObject
#print axioms JsProof.Test262.SimpleFormal.withValue
#print axioms JsProof.Test262.SimpleFormal.withFunction
#print axioms JsProof.Test262.SimpleFormal.global
#print axioms JsProof.Test262.SimpleFormal.evalHead
#print axioms JsProof.Test262.SimpleFormal.reserve
#print axioms JsProof.Test262.SimpleFormal.before
#print axioms JsProof.Test262.SimpleFormal.ready
#print axioms JsProof.Test262.SimpleFormal.activation
#print axioms JsProof.Test262.SimpleFormal.localEval
#print axioms JsProof.Test262.SimpleFormal.after
#print axioms JsProof.Test262.SimpleFormal.declarations
#print axioms JsProof.Test262.SimpleFormal.Called
#print axioms JsProof.Test262.SimpleFormal.one_call
#print axioms JsProof.Test262.SimpleFormal.shadows
#print axioms JsProof.Test262.SimpleFormal.Program
#print axioms JsProof.Test262.SimpleFormal.expression
#print axioms JsProof.Test262.SimpleFormal.invocation
#print axioms JsProof.Test262.SimpleFormal.parse
#print axioms JsProof.Test262.SimpleFormal.approved
#print axioms JsProof.Test262.SimpleFormal.Restricted
#print axioms JsProof.Test262.SimpleFormal.policy
#print axioms JsProof.Test262.SimpleFormal.Effects
#print axioms JsProof.Test262.SimpleFormal.approved_iff
#print axioms JsProof.Test262.SimpleFormal.Pass
#print axioms JsProof.Test262.SimpleFormal.verified
#print axioms JsProof.Test262.SimpleFormal.Pass.replay
