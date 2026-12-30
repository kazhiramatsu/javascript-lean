import Test262SmStrictControl
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.SmStrictControl.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved

example : (perform (GeneratorMeta.ascii "with(1){}") base).map Prod.fst =
    some (.normal .undef) := by kernel_rfl
example : (perform (GeneratorMeta.ascii "'use strict';with (1){}") base).map Prod.fst =
    some .syntaxError := by kernel_rfl
example : (perform (GeneratorMeta.ascii "delete Object()") base).map Prod.fst =
    some (.normal (GeneratorMeta.flag true)) := by kernel_rfl
example : (perform (GeneratorMeta.ascii "'use strict';with (1) { f() }") base).isSome =
    false := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"delete (((x)))\",parsesSuccessfully,parseRaisesException(SyntaxError)),true);" = some true := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"with(1){}\",completesNormally,raisesException(SyntaxError)),true);" = some true := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"delete Object()\",returns(true),returns(true)),true);" = some true := by kernel_rfl
example : inspect "assert.sameValue(parsesSuccessfully(\"function f(){'use strict';};with(1){}\"),true)" = some true := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"function f(){'use strict';delete ((x))}\",parseRaisesException(SyntaxError),parseRaisesException(SyntaxError)),true);" = some true := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"function f(){delete ((x))}\",parsesSuccessfully,parseRaisesException(SyntaxError)),true);" = some true := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"function f(){'use strict';with(1){}}\",parseRaisesException(SyntaxError),parseRaisesException(SyntaxError)),true);" = some true := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"delete x.y\",parsesSuccessfully,parsesSuccessfully),true);" = some true := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"delete ((x))\",parsesSuccessfully,parsesSuccessfully),true);" = some false := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"with(1){}\",completesNormally,completesNormally),true);" = some false := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"delete Object()\",returns(true),raisesException(SyntaxError)),true);" = some false := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"delete Object()\",returns(true),parseRaisesException(SyntaxError)),true);" = some false := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"with(1) { x(); }\",completesNormally,raisesException(SyntaxError)),true);" = some false := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"function f(){'use\\\\x20strict';with(1){}}\",parseRaisesException(SyntaxError),parseRaisesException(SyntaxError)),true);" = some false := by kernel_rfl
example : inspect "assert.sameValue(parsesSuccessfully(\"function f(){'use strict';with(1){}\"),true)" = some false := by kernel_rfl
example : inspect "assert.sameValue(raisesException(TypeError)(\"function f(){'use strict';};with(1){}\"),true)" = none := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"delete x.y()\",returns(true),returns(true)),true);" = some false := by kernel_rfl

end JsProof.Test262.SmStrictControl.Tests

#print axioms JsProof.Test262.SmStrictControl.lex
#print axioms JsProof.Test262.SmStrictControl.Program
#print axioms JsProof.Test262.SmStrictControl.parse
#print axioms JsProof.Test262.SmStrictControl.Term
#print axioms JsProof.Test262.SmStrictControl.Site
#print axioms JsProof.Test262.SmStrictControl.Form
#print axioms JsProof.Test262.SmStrictControl.Site.effective
#print axioms JsProof.Test262.SmStrictControl.reject
#print axioms JsProof.Test262.SmStrictControl.Form.invalid
#print axioms JsProof.Test262.SmStrictControl.Form.Legal
#print axioms JsProof.Test262.SmStrictControl.legal_iff
#print axioms JsProof.Test262.SmStrictControl.grouped
#print axioms JsProof.Test262.SmStrictControl.inner
#print axioms JsProof.Test262.SmStrictControl.isolated
#print axioms JsProof.Test262.SmStrictControl.parenthesized
#print axioms JsProof.Test262.SmStrictControl.statement
#print axioms JsProof.Test262.SmStrictControl.form
#print axioms JsProof.Test262.SmStrictControl.World
#print axioms JsProof.Test262.SmStrictControl.empty
#print axioms JsProof.Test262.SmStrictControl.boxState
#print axioms JsProof.Test262.SmStrictControl.scopedRun
#print axioms JsProof.Test262.SmStrictControl.boxed
#print axioms JsProof.Test262.SmStrictControl.ordinary
#print axioms JsProof.Test262.SmStrictControl.objectCall
#print axioms JsProof.Test262.SmStrictControl.operand
#print axioms JsProof.Test262.SmStrictControl.nonReference
#print axioms JsProof.Test262.SmStrictControl.asEval
#print axioms JsProof.Test262.SmStrictControl.syntax_iff
#print axioms JsProof.Test262.SmStrictControl.evaluate
#print axioms JsProof.Test262.SmStrictControl.engine
#print axioms JsProof.Test262.SmStrictControl.direct
#print axioms JsProof.Test262.SmStrictControl.perform
#print axioms JsProof.Test262.SmStrictControl.Performed
#print axioms JsProof.Test262.SmStrictControl.unsupported
#print axioms JsProof.Test262.SmStrictControl.disabled
#print axioms JsProof.Test262.SmStrictControl.performed
#print axioms JsProof.Test262.SmStrictControl.expectations
#print axioms JsProof.Test262.SmStrictControl.base
#print axioms JsProof.Test262.SmStrictControl.evaluateProbe
#print axioms JsProof.Test262.SmStrictControl.rebase
#print axioms JsProof.Test262.SmStrictControl.oracle
#print axioms JsProof.Test262.SmStrictControl.Checked
#print axioms JsProof.Test262.SmStrictControl.correct
#print axioms JsProof.Test262.SmStrictControl.approved
#print axioms JsProof.Test262.SmStrictControl.Runs
#print axioms JsProof.Test262.SmStrictControl.approved_iff
#print axioms JsProof.Test262.SmStrictControl.Pass
#print axioms JsProof.Test262.SmStrictControl.verified
#print axioms JsProof.Test262.SmStrictControl.Pass.replay
#print axioms JsProof.Test262.SmStrictControl.Pass.every
