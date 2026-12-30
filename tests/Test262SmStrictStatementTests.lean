import Test262SmStrictStatement
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.SmStrictStatement.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved

example : inspect "assert.sameValue(testLenientAndStrict(\"function f(){}\",parsesSuccessfully,parsesSuccessfully),true);" = some true := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"{(function f(){});}\",parsesSuccessfully,parsesSuccessfully),true);" = some true := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"if(true)function f(){}\",parsesSuccessfully,parseRaisesException(SyntaxError)),true);" = some true := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"while(true)function f(){}\",parseRaisesException(SyntaxError),parseRaisesException(SyntaxError)),true);" = some true := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"do function f(){}while(true);\",parseRaisesException(SyntaxError),parseRaisesException(SyntaxError)),true);" = some true := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"for(;;)function f(){}\",parseRaisesException(SyntaxError),parseRaisesException(SyntaxError)),true);" = some true := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"for(x in [])function f(){}\",parseRaisesException(SyntaxError),parseRaisesException(SyntaxError)),true);" = some true := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"with(o)function f(){}\",parseRaisesException(SyntaxError),parseRaisesException(SyntaxError)),true);" = some true := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"switch(1){case 1:function f(){}}\",parsesSuccessfully,parsesSuccessfully),true);" = some true := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"x:function f(){}\",parsesSuccessfully,parseRaisesException(SyntaxError)),true);" = some true := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"try{function f(){}}catch(x){}\",parsesSuccessfully,parsesSuccessfully),true);" = some true := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"if(true)(function f(){})\",parsesSuccessfully,parsesSuccessfully),true);" = some true := by kernel_rfl
example : inspect "assert.sameValue(parsesSuccessfully(\"function f(){function g(){}}\"),true);" = some true := by kernel_rfl
example : inspect "assert.sameValue(parsesSuccessfully(\"function f(){if(true)function g(){}}\"),true);" = some true := by kernel_rfl
example : inspect "assert.sameValue(parseRaisesException(SyntaxError)(\"function f(){'use strict';if(true)function g(){}}\"),true);" = some true := by kernel_rfl
example : inspect "assert.sameValue(parsesSuccessfully(\"function f(){'use strict';{function g(){}}}\"),true);" = some true := by kernel_rfl
example : inspect "assert.sameValue(parsesSuccessfully(\"function f(){'use strict';if(true)(function g(){})}\"),true);" = some true := by kernel_rfl
example : inspect "assert.sameValue(parsesSuccessfully(\"function f(){'use strict';{(function g(){})}}\"),true);" = some true := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"function f(){}\",completesNormally,completesNormally),true);" = some true := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"{function f(){}}\",completesNormally,completesNormally),true);" = some true := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"if(true)function f(){}\",parsesSuccessfully,parsesSuccessfully),true);" = some false := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"while(true)function f(){}\",parsesSuccessfully,parseRaisesException(SyntaxError)),true);" = some false := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"if(true)x:function f(){}\",parseRaisesException(SyntaxError),parseRaisesException(SyntaxError)),true);" = some false := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"if(true)function f(){}else function f(){}\",parseRaisesException(SyntaxError),parseRaisesException(SyntaxError)),true);" = some false := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"if(true)(function f(){})\",parsesSuccessfully,parseRaisesException(SyntaxError)),true);" = some false := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"x:function f(){}\",parseRaisesException(SyntaxError),parseRaisesException(SyntaxError)),true);" = some false := by kernel_rfl
example : inspect "assert.sameValue(parsesSuccessfully(\"function f(){'use strict';if(true)function g(){}}\"),true);" = some false := by kernel_rfl
example : inspect "assert.sameValue(parseRaisesException(SyntaxError)(\"function f(){'use strict';if(true)function g(){}\"),true);" = some false := by kernel_rfl
example : inspect "assert.sameValue(parseRaisesException(SyntaxError)(\"function f(){}{\"),true);" = some false := by kernel_rfl
example : inspect "assert.sameValue(completesNormally(\"if(true)function f(){}\"),true);" = some false := by kernel_rfl
example : inspect "assert.sameValue(parseRaisesException(SyntaxError)(\"do (function f(){})while(true);\"),true);" = some false := by kernel_rfl
example : inspect "assert.sameValue(parsesSuccessfully(\"with(o)(function f(){})\"),true);" = some true := by kernel_rfl
example : inspect "assert.sameValue(parsesSuccessfully(\"while(true)(function f(){})\"),true);" = some true := by kernel_rfl
example : inspect "assert.sameValue(parsesSuccessfully(\"for(;;)(function f(){})\"),true);" = some true := by kernel_rfl
example : inspect "assert.sameValue(parsesSuccessfully(\"for(x in [])(function f(){})\"),true);" = some true := by kernel_rfl
example : inspect "assert.sameValue(parsesSuccessfully(\"do (function f(){});while(true);\"),true);" = some true := by kernel_rfl
example : inspect "assert.sameValue(parsesSuccessfully(\"function f(){'use strict';with(o)(function f(){})}\"),true);" = some false := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"function f(){if(true)function g(){}}\",parsesSuccessfully,parseRaisesException(SyntaxError)),true);" = some true := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"if(true)function f(){}\",parsesSuccessfully,parseRaisesException(SyntaxError)),true);oops()" = none := by kernel_rfl

end JsProof.Test262.SmStrictStatement.Tests

#print axioms JsProof.Test262.SmStrictStatement.lex
#print axioms JsProof.Test262.SmStrictStatement.scheme
#print axioms JsProof.Test262.SmStrictStatement.piece
#print axioms JsProof.Test262.SmStrictStatement.Program
#print axioms JsProof.Test262.SmStrictStatement.parse
#print axioms JsProof.Test262.SmStrictStatement.Place
#print axioms JsProof.Test262.SmStrictStatement.Kind
#print axioms JsProof.Test262.SmStrictStatement.Form
#print axioms JsProof.Test262.SmStrictStatement.Form.strict
#print axioms JsProof.Test262.SmStrictStatement.Place.list
#print axioms JsProof.Test262.SmStrictStatement.Place.annex
#print axioms JsProof.Test262.SmStrictStatement.Permitted
#print axioms JsProof.Test262.SmStrictStatement.reject
#print axioms JsProof.Test262.SmStrictStatement.permitted_iff
#print axioms JsProof.Test262.SmStrictStatement.Form.Legal
#print axioms JsProof.Test262.SmStrictStatement.Form.invalid
#print axioms JsProof.Test262.SmStrictStatement.legal_iff
#print axioms JsProof.Test262.SmStrictStatement.inherited
#print axioms JsProof.Test262.SmStrictStatement.noAnnexLoop
#print axioms JsProof.Test262.SmStrictStatement.strictAnnex
#print axioms JsProof.Test262.SmStrictStatement.emptyFunction
#print axioms JsProof.Test262.SmStrictStatement.core
#print axioms JsProof.Test262.SmStrictStatement.placed
#print axioms JsProof.Test262.SmStrictStatement.item
#print axioms JsProof.Test262.SmStrictStatement.nested
#print axioms JsProof.Test262.SmStrictStatement.shape
#print axioms JsProof.Test262.SmStrictStatement.activation
#print axioms JsProof.Test262.SmStrictStatement.leave
#print axioms JsProof.Test262.SmStrictStatement.block
#print axioms JsProof.Test262.SmStrictStatement.stage
#print axioms JsProof.Test262.SmStrictStatement.allocated
#print axioms JsProof.Test262.SmStrictStatement.closure
#print axioms JsProof.Test262.SmStrictStatement.Bound
#print axioms JsProof.Test262.SmStrictStatement.staged
#print axioms JsProof.Test262.SmStrictStatement.output
#print axioms JsProof.Test262.SmStrictStatement.asEval
#print axioms JsProof.Test262.SmStrictStatement.run
#print axioms JsProof.Test262.SmStrictStatement.engine
#print axioms JsProof.Test262.SmStrictStatement.Completed
#print axioms JsProof.Test262.SmStrictStatement.completed
#print axioms JsProof.Test262.SmStrictStatement.normal
#print axioms JsProof.Test262.SmStrictStatement.direct
#print axioms JsProof.Test262.SmStrictStatement.Returned
#print axioms JsProof.Test262.SmStrictStatement.admitted
#print axioms JsProof.Test262.SmStrictStatement.returned_iff
#print axioms JsProof.Test262.SmStrictStatement.oracle
#print axioms JsProof.Test262.SmStrictStatement.Checked
#print axioms JsProof.Test262.SmStrictStatement.correct
#print axioms JsProof.Test262.SmStrictStatement.approved
#print axioms JsProof.Test262.SmStrictStatement.Runs
#print axioms JsProof.Test262.SmStrictStatement.approved_iff
#print axioms JsProof.Test262.SmStrictStatement.Pass
#print axioms JsProof.Test262.SmStrictStatement.verified
#print axioms JsProof.Test262.SmStrictStatement.Pass.replay
