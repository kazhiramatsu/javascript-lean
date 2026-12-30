import Test262SmStrictGlobal
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.SmStrictGlobal.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved

example : inspect "assert.sameValue(testLenientAndStrict(\"undeclared = 19;\",completesNormally,raisesException(ReferenceError)),true);\nassert.sameValue(testLenientAndStrict(\"var var_declared;var_declared = 5;\",completesNormally,completesNormally),true);\nassert.sameValue(testLenientAndStrict(\"undeclared_at_compiletime = 41;\",parsesSuccessfully,parsesSuccessfully),true);\nfunction obj(){var o={x:1,y:1};Object.defineProperty(o,\"x\",{writable:false});return o;}function in_strict_with(expr){return \"with (obj()) {(function (){'use strict';\"+expr+\"})();}\";}assert.sameValue(raisesException(TypeError)(in_strict_with(\"x=42;y=17;\")),true);\nassert.sameValue(raisesException(TypeError)(in_strict_with(\"x ++;\")),true);\nassert.sameValue(raisesException(TypeError)(in_strict_with(\"-- x;\")),true);\nassert.sameValue(raisesException(TypeError)(in_strict_with(\"++ x;\")),true);\nassert.sameValue(raisesException(TypeError)(in_strict_with(\"x--;\")),true);" = some true := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"undeclared = 19;\",completesNormally,raisesException(ReferenceError)),true);\nassert.sameValue(testLenientAndStrict(\"var var_declared;var_declared = 5;\",completesNormally,completesNormally),true);\nassert.sameValue(testLenientAndStrict(\"undeclared_at_compiletime = 41;\",parsesSuccessfully,parsesSuccessfully),true);\nfunction obj(){var o={x:1,y:1};Object.defineProperty(o,\"x\",{writable:false});return o;}function in_strict_with(expr){return \"with (obj()) {(function (){'use strict';\"+expr+\"})();}\";}assert.sameValue(raisesException(TypeError)(in_strict_with(\"x++;\")),true);" = some true := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"undeclared = 19;\",completesNormally,raisesException(ReferenceError)),true);\nassert.sameValue(testLenientAndStrict(\"var var_declared;var_declared = 5;\",completesNormally,completesNormally),true);\nassert.sameValue(testLenientAndStrict(\"undeclared_at_compiletime = 41;\",parsesSuccessfully,parsesSuccessfully),true);\nfunction obj(){var o={x:1,y:1};Object.defineProperty(o,\"x\",{writable:false});return o;}function in_strict_with(expr){return \"with (obj()) {(function (){'use strict';\"+expr+\"})();}\";}" = some false := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"undeclared = 19;\",raisesException(ReferenceError),raisesException(ReferenceError)),true);\nassert.sameValue(testLenientAndStrict(\"var var_declared;var_declared = 5;\",completesNormally,completesNormally),true);\nassert.sameValue(testLenientAndStrict(\"undeclared_at_compiletime = 41;\",parsesSuccessfully,parsesSuccessfully),true);\nfunction obj(){var o={x:1,y:1};Object.defineProperty(o,\"x\",{writable:false});return o;}function in_strict_with(expr){return \"with (obj()) {(function (){'use strict';\"+expr+\"})();}\";}assert.sameValue(raisesException(TypeError)(in_strict_with(\"x++;\")),true);" = some false := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"undeclared = 19;\",completesNormally,completesNormally),true);\nassert.sameValue(testLenientAndStrict(\"var var_declared;var_declared = 5;\",completesNormally,completesNormally),true);\nassert.sameValue(testLenientAndStrict(\"undeclared_at_compiletime = 41;\",parsesSuccessfully,parsesSuccessfully),true);\nfunction obj(){var o={x:1,y:1};Object.defineProperty(o,\"x\",{writable:false});return o;}function in_strict_with(expr){return \"with (obj()) {(function (){'use strict';\"+expr+\"})();}\";}assert.sameValue(raisesException(TypeError)(in_strict_with(\"x++;\")),true);" = some false := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"undeclared = 19;\",completesNormally,raisesException(ReferenceError)),true);\nassert.sameValue(testLenientAndStrict(\"var var_declared;var_declared = 5;\",completesNormally,completesNormally),true);\nassert.sameValue(testLenientAndStrict(\"undeclared_at_compiletime = 41;\",completesNormally,parsesSuccessfully),true);\nfunction obj(){var o={x:1,y:1};Object.defineProperty(o,\"x\",{writable:false});return o;}function in_strict_with(expr){return \"with (obj()) {(function (){'use strict';\"+expr+\"})();}\";}assert.sameValue(raisesException(TypeError)(in_strict_with(\"x++;\")),true);" = some false := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"undeclared2 = 19;\",completesNormally,raisesException(ReferenceError)),true);\nassert.sameValue(testLenientAndStrict(\"var var_declared;var_declared = 5;\",completesNormally,completesNormally),true);\nassert.sameValue(testLenientAndStrict(\"undeclared_at_compiletime = 41;\",parsesSuccessfully,parsesSuccessfully),true);\nfunction obj(){var o={x:1,y:1};Object.defineProperty(o,\"x\",{writable:false});return o;}function in_strict_with(expr){return \"with (obj()) {(function (){'use strict';\"+expr+\"})();}\";}assert.sameValue(raisesException(TypeError)(in_strict_with(\"x++;\")),true);" = some false := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"undeclared = 19;\",completesNormally,raisesException(ReferenceError)),true);\nassert.sameValue(testLenientAndStrict(\"var_declared = 5;\",completesNormally,completesNormally),true);\nassert.sameValue(testLenientAndStrict(\"undeclared_at_compiletime = 41;\",parsesSuccessfully,parsesSuccessfully),true);\nfunction obj(){var o={x:1,y:1};Object.defineProperty(o,\"x\",{writable:false});return o;}function in_strict_with(expr){return \"with (obj()) {(function (){'use strict';\"+expr+\"})();}\";}assert.sameValue(raisesException(TypeError)(in_strict_with(\"x++;\")),true);" = some false := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"undeclared = 19;\",completesNormally,raisesException(ReferenceError)),true);\nassert.sameValue(testLenientAndStrict(\"var var_declared;var_declared = 5;\",completesNormally,completesNormally),true);\nassert.sameValue(testLenientAndStrict(\"undeclared_at_compiletime = 41;\",parsesSuccessfully,parsesSuccessfully),true);\nfunction obj(){var o={x:1,y:1};Object.defineProperty(o,\"x\",{writable:true});return o;}function in_strict_with(expr){return \"with (obj()) {(function (){'use strict';\"+expr+\"})();}\";}assert.sameValue(raisesException(TypeError)(in_strict_with(\"x++;\")),true);" = none := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"undeclared = 19;\",completesNormally,raisesException(ReferenceError)),true);\nassert.sameValue(testLenientAndStrict(\"var var_declared;var_declared = 5;\",completesNormally,completesNormally),true);\nassert.sameValue(testLenientAndStrict(\"undeclared_at_compiletime = 41;\",parsesSuccessfully,parsesSuccessfully),true);\nfunction obj(){var o={x:1,y:1};Object.defineProperty(o,\"x\",{writable:false});return\no;}function in_strict_with(expr){return \"with (obj()) {(function (){'use strict';\"+expr+\"})();}\";}assert.sameValue(raisesException(TypeError)(in_strict_with(\"x++;\")),true);" = none := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"undeclared = 19;\",completesNormally,raisesException(ReferenceError)),true);\nassert.sameValue(testLenientAndStrict(\"var var_declared;var_declared = 5;\",completesNormally,completesNormally),true);\nassert.sameValue(testLenientAndStrict(\"undeclared_at_compiletime = 41;\",parsesSuccessfully,parsesSuccessfully),true);\nfunction obj(){var o={x:1,y:1};Object.defineProperty(o,\"x\",{writable:false});return o;}function in_strict_with(expr){return\n\"with (obj()) {(function (){'use strict';\"+expr+\"})();}\";}assert.sameValue(raisesException(TypeError)(in_strict_with(\"x++;\")),true);" = none := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"undeclared = 19;\",completesNormally,raisesException(ReferenceError)),true);\nassert.sameValue(testLenientAndStrict(\"var var_declared;var_declared = 5;\",completesNormally,completesNormally),true);\nassert.sameValue(testLenientAndStrict(\"undeclared_at_compiletime = 41;\",parsesSuccessfully,parsesSuccessfully),true);\nfunction obj(){var o={x:1,y:1};Object.defineProperty(o,\"x\",{writable:false});return o;}function in_strict_with(expr){return \"with (obj()) {(function (){'use strict';\"+expr+\"})();}\";}assert.sameValue(raisesException(TypeError)(in_strict_with(\"x\\n++;\")),true);" = some false := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"undeclared = 19;\",completesNormally,raisesException(ReferenceError)),true);\nassert.sameValue(testLenientAndStrict(\"var var_declared;var_declared = 5;\",completesNormally,completesNormally),true);\nassert.sameValue(testLenientAndStrict(\"undeclared_at_compiletime = 41;\",parsesSuccessfully,parsesSuccessfully),true);\nfunction obj(){var o={x:1,y:1};Object.defineProperty(o,\"x\",{writable:false});return o;}function in_strict_with(expr){return \"with (obj()) {(function (){\"+expr+\"})();}\";}assert.sameValue(raisesException(TypeError)(in_strict_with(\"x++;\")),true);" = some false := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"undeclared = 19;\",completesNormally,raisesException(ReferenceError)),true);\nassert.sameValue(testLenientAndStrict(\"var var_declared;var_declared = 5;\",completesNormally,completesNormally),true);\nassert.sameValue(testLenientAndStrict(\"undeclared_at_compiletime = 41;\",parsesSuccessfully,parsesSuccessfully),true);\nfunction obj(){var o={x:1,y:1};Object.defineProperty(o,\"x\",{writable:false});return o;}function in_strict_with(expr){return \"with (obj()) {(function (){'use strict';\"+expr+\"})();}\";}assert.sameValue(raisesException(TypeError)(in_strict_with(\"x=1;\")),true);" = some false := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"undeclared = 19;\",completesNormally,raisesException(ReferenceError)),true);\nassert.sameValue(testLenientAndStrict(\"var var_declared;var_declared = 5;\",completesNormally,completesNormally),true);\nassert.sameValue(testLenientAndStrict(\"undeclared_at_compiletime = 41;\",parsesSuccessfully,parsesSuccessfully),true);\nfunction obj(){var o={x:1,y:1};Object.defineProperty(o,\"x\",{writable:false});return o;}function in_strict_with(expr){return \"with (obj()) {(function (){'use strict';\"+expr+\"})();}\";}assert.sameValue(raisesException(TypeError)(in_strict_with(\"y++;\")),true);" = some false := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"undeclared = 19;\",completesNormally,raisesException(ReferenceError)),true);\nassert.sameValue(testLenientAndStrict(\"var var_declared;var_declared = 5;\",completesNormally,completesNormally),true);\nassert.sameValue(testLenientAndStrict(\"undeclared_at_compiletime = 41;\",parsesSuccessfully,parsesSuccessfully),true);\nfunction obj(){var o={x:1,y:1};Object.defineProperty(o,\"x\",{writable:false});return o;}function in_strict_with(expr){return \"with (obj()) {(function (){'use strict';\"+expr+\"})();}\";}assert.sameValue(raisesException(TypeError)(in_strict_with(\"x++;x++;\")),true);" = some false := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"undeclared = 19;\",completesNormally,raisesException(ReferenceError)),true);\nassert.sameValue(testLenientAndStrict(\"var var_declared;var_declared = 5;\",completesNormally,completesNormally),true);\nassert.sameValue(testLenientAndStrict(\"undeclared_at_compiletime = 41;\",parsesSuccessfully,parsesSuccessfully),true);\nfunction obj(){var o={x:1,y:1};Object.defineProperty(o,\"x\",{writable:false});return o;}function in_strict_with(expr){return \"with (obj()) {(function (){'use strict';\"+expr+\"})();}\";}assert.sameValue(raisesException(TypeError)(in_strict_with(\"x++;\")),true);0;" = none := by kernel_rfl

end JsProof.Test262.SmStrictGlobal.Tests

#print axioms JsProof.Test262.SmStrictGlobal.lex
#print axioms JsProof.Test262.SmStrictGlobal.scheme
#print axioms JsProof.Test262.SmStrictGlobal.piece
#print axioms JsProof.Test262.SmStrictGlobal.Test
#print axioms JsProof.Test262.SmStrictGlobal.Pair
#print axioms JsProof.Test262.SmStrictGlobal.Program
#print axioms JsProof.Test262.SmStrictGlobal.test
#print axioms JsProof.Test262.SmStrictGlobal.paired
#print axioms JsProof.Test262.SmStrictGlobal.factory
#print axioms JsProof.Test262.SmStrictGlobal.attempts
#print axioms JsProof.Test262.SmStrictGlobal.parse
#print axioms JsProof.Test262.SmStrictGlobal.Subject
#print axioms JsProof.Test262.SmStrictGlobal.Subject.lhs
#print axioms JsProof.Test262.SmStrictGlobal.operand
#print axioms JsProof.Test262.SmStrictGlobal.Action
#print axioms JsProof.Test262.SmStrictGlobal.act
#print axioms JsProof.Test262.SmStrictGlobal.wrapped
#print axioms JsProof.Test262.SmStrictGlobal.Program.code
#print axioms JsProof.Test262.SmStrictGlobal.H
#print axioms JsProof.Test262.SmStrictGlobal.global
#print axioms JsProof.Test262.SmStrictGlobal.proto
#print axioms JsProof.Test262.SmStrictGlobal.ctor
#print axioms JsProof.Test262.SmStrictGlobal.exception
#print axioms JsProof.Test262.SmStrictGlobal.start
#print axioms JsProof.Test262.SmStrictGlobal.afterError
#print axioms JsProof.Test262.SmStrictGlobal.created
#print axioms JsProof.Test262.SmStrictGlobal.backwards
#print axioms JsProof.Test262.SmStrictGlobal.context
#print axioms JsProof.Test262.SmStrictGlobal.scope
#print axioms JsProof.Test262.SmStrictGlobal.put
#print axioms JsProof.Test262.SmStrictGlobal.Ordered
#print axioms JsProof.Test262.SmStrictGlobal.ordered
#print axioms JsProof.Test262.SmStrictGlobal.reversed
#print axioms JsProof.Test262.SmStrictGlobal.localStart
#print axioms JsProof.Test262.SmStrictGlobal.localId
#print axioms JsProof.Test262.SmStrictGlobal.declared
#print axioms JsProof.Test262.SmStrictGlobal.LocalAssignment
#print axioms JsProof.Test262.SmStrictGlobal.local_assignment
#print axioms JsProof.Test262.SmStrictGlobal.fresh
#print axioms JsProof.Test262.SmStrictGlobal.lock
#print axioms JsProof.Test262.SmStrictGlobal.locked
#print axioms JsProof.Test262.SmStrictGlobal.realm
#print axioms JsProof.Test262.SmStrictGlobal.chainOfScopes
#print axioms JsProof.Test262.SmStrictGlobal.x
#print axioms JsProof.Test262.SmStrictGlobal.y
#print axioms JsProof.Test262.SmStrictGlobal.factory_result
#print axioms JsProof.Test262.SmStrictGlobal.Resolved
#print axioms JsProof.Test262.SmStrictGlobal.resolves
#print axioms JsProof.Test262.SmStrictGlobal.writeTo
#print axioms JsProof.Test262.SmStrictGlobal.updating
#print axioms JsProof.Test262.SmStrictGlobal.firstStep
#print axioms JsProof.Test262.SmStrictGlobal.Stops
#print axioms JsProof.Test262.SmStrictGlobal.stops
#print axioms JsProof.Test262.SmStrictGlobal.propagated
#print axioms JsProof.Test262.SmStrictGlobal.y_would_change
#print axioms JsProof.Test262.SmStrictGlobal.Pair.code
#print axioms JsProof.Test262.SmStrictGlobal.Pair.expected
#print axioms JsProof.Test262.SmStrictGlobal.Subject.action
#print axioms JsProof.Test262.SmStrictGlobal.Subject.body
#print axioms JsProof.Test262.SmStrictGlobal.readOne
#print axioms JsProof.Test262.SmStrictGlobal.ReadOne
#print axioms JsProof.Test262.SmStrictGlobal.read_iff
#print axioms JsProof.Test262.SmStrictGlobal.both
#print axioms JsProof.Test262.SmStrictGlobal.ReadBoth
#print axioms JsProof.Test262.SmStrictGlobal.pair_iff
#print axioms JsProof.Test262.SmStrictGlobal.decode
#print axioms JsProof.Test262.SmStrictGlobal.decoded
#print axioms JsProof.Test262.SmStrictGlobal.external
#print axioms JsProof.Test262.SmStrictGlobal.Retry
#print axioms JsProof.Test262.SmStrictGlobal.retry
#print axioms JsProof.Test262.SmStrictGlobal.localVar
#print axioms JsProof.Test262.SmStrictGlobal.Scoped
#print axioms JsProof.Test262.SmStrictGlobal.scoped_var
#print axioms JsProof.Test262.SmStrictGlobal.OnlyParse
#print axioms JsProof.Test262.SmStrictGlobal.untouched
#print axioms JsProof.Test262.SmStrictGlobal.model
#print axioms JsProof.Test262.SmStrictGlobal.request
#print axioms JsProof.Test262.SmStrictGlobal.succeeded
#print axioms JsProof.Test262.SmStrictGlobal.Attempt
#print axioms JsProof.Test262.SmStrictGlobal.succeeded_iff
#print axioms JsProof.Test262.SmStrictGlobal.Steps
#print axioms JsProof.Test262.SmStrictGlobal.all_iff
#print axioms JsProof.Test262.SmStrictGlobal.Steps.effects
#print axioms JsProof.Test262.SmStrictGlobal.check
#print axioms JsProof.Test262.SmStrictGlobal.approved
#print axioms JsProof.Test262.SmStrictGlobal.Trace
#print axioms JsProof.Test262.SmStrictGlobal.Runs
#print axioms JsProof.Test262.SmStrictGlobal.approved_iff
#print axioms JsProof.Test262.SmStrictGlobal.Pass
#print axioms JsProof.Test262.SmStrictGlobal.verified
#print axioms JsProof.Test262.SmStrictGlobal.Pass.replay
