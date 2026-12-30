import Test262SmStrictFormals
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.SmStrictFormals.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved

example : inspect "assert.sameValue(testLenientAndStrict(\"function f(x,y,x){}\",parsesSuccessfully,parseRaisesException(SyntaxError)),true);" = some true := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"Function(\\\"a\\\",\\\"a\\\",\\\"'use strict'\\\")\",raisesException(SyntaxError),raisesException(SyntaxError)),true);" = some true := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"Function(\\\"eval\\\",\\\"\\\")\",completesNormally,completesNormally),true);" = some true := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"({ set x([x]){\\\"use strict\\\";} })\",parseRaisesException(SyntaxError),parseRaisesException(SyntaxError)),true);" = some true := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"function eval(){\\\"use strict\\\"}\",parseRaisesException(SyntaxError),parseRaisesException(SyntaxError)),true);" = some true := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"function f(x,[arguments]){}\",parsesSuccessfully,parseRaisesException(SyntaxError)),true);" = some true := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"function f(x,[x]){}\",parseRaisesException(SyntaxError),parseRaisesException(SyntaxError)),true);" = some true := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"function f([x,x]){}\",parseRaisesException(SyntaxError),parseRaisesException(SyntaxError)),true);" = some true := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"function f(x,z,y){}\",parsesSuccessfully,parsesSuccessfully),true);" = some true := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"(function(x,y,x){})\",parsesSuccessfully,parseRaisesException(SyntaxError)),true);" = some true := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"({set x({x:arguments}){}})\",parsesSuccessfully,parseRaisesException(SyntaxError)),true);" = some true := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"function f() { 'use strict' };\",parsesSuccessfully,parsesSuccessfully),true);" = some true := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"function f([x]){}\",parsesSuccessfully,parsesSuccessfully),true);" = some true := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"Function('x','x','')\",completesNormally,completesNormally),true);" = some true := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"Function('arguments',\\\"'use strict';\\\")\",raisesException(SyntaxError),raisesException(SyntaxError)),true);" = some true := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"Function('x','z',\\\"'use strict';\\\")\",completesNormally,completesNormally),true);" = some true := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"function f(x,x){}\",parsesSuccessfully,parsesSuccessfully),true);" = some false := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"({set x([x]){'use strict';}})\",parsesSuccessfully,parsesSuccessfully),true);" = some false := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"function f([x,x]){}\",parsesSuccessfully,parseRaisesException(SyntaxError)),true);" = some false := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"function f(x,[x]){}\",parsesSuccessfully,parseRaisesException(SyntaxError)),true);" = some false := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"function eval(){}\",parsesSuccessfully,parsesSuccessfully),true);" = some false := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"function f(y){'use strict';z()}\",parsesSuccessfully,parsesSuccessfully),true);" = some false := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"function f(...x){}\",parseRaisesException(SyntaxError),parseRaisesException(SyntaxError)),true);" = some false := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"Function('x','x','')\",completesNormally,raisesException(SyntaxError)),true);" = some false := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"Function('x','x','')\",raisesException(SyntaxError),raisesException(SyntaxError)),true);" = some false := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"Function('x','x',\\\"'use strict'\\\")\",completesNormally,completesNormally),true);" = some false := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"Function('x','x','???')\",raisesException(SyntaxError),raisesException(SyntaxError)),true);" = some false := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"function f(x,){'use strict';}\",parseRaisesException(SyntaxError),parseRaisesException(SyntaxError)),true);" = some false := by kernel_rfl

end JsProof.Test262.SmStrictFormals.Tests

#print axioms JsProof.Test262.SmStrictFormals.arity_iff
#print axioms JsProof.Test262.SmStrictFormals.signature_iff
#print axioms JsProof.Test262.SmStrictFormals.Form
#print axioms JsProof.Test262.SmStrictFormals.Form.names
#print axioms JsProof.Test262.SmStrictFormals.clear
#print axioms JsProof.Test262.SmStrictFormals.clear_iff
#print axioms JsProof.Test262.SmStrictFormals.Form.valid
#print axioms JsProof.Test262.SmStrictFormals.Form.invalid
#print axioms JsProof.Test262.SmStrictFormals.Form.Legal
#print axioms JsProof.Test262.SmStrictFormals.legal_iff
#print axioms JsProof.Test262.SmStrictFormals.duplicates
#print axioms JsProof.Test262.SmStrictFormals.lex
#print axioms JsProof.Test262.SmStrictFormals.scheme
#print axioms JsProof.Test262.SmStrictFormals.piece
#print axioms JsProof.Test262.SmStrictFormals.Program
#print axioms JsProof.Test262.SmStrictFormals.parse
#print axioms JsProof.Test262.SmStrictFormals.permitted
#print axioms JsProof.Test262.SmStrictFormals.name
#print axioms JsProof.Test262.SmStrictFormals.pattern
#print axioms JsProof.Test262.SmStrictFormals.parameters
#print axioms JsProof.Test262.SmStrictFormals.list
#print axioms JsProof.Test262.SmStrictFormals.body
#print axioms JsProof.Test262.SmStrictFormals.method
#print axioms JsProof.Test262.SmStrictFormals.functionForm
#print axioms JsProof.Test262.SmStrictFormals.Dynamic
#print axioms JsProof.Test262.SmStrictFormals.dynamic
#print axioms JsProof.Test262.SmStrictFormals.arguments
#print axioms JsProof.Test262.SmStrictFormals.assembled
#print axioms JsProof.Test262.SmStrictFormals.generated
#print axioms JsProof.Test262.SmStrictFormals.Parsed
#print axioms JsProof.Test262.SmStrictFormals.generated_source
#print axioms JsProof.Test262.SmStrictFormals.Store
#print axioms JsProof.Test262.SmStrictFormals.create
#print axioms JsProof.Test262.SmStrictFormals.Created
#print axioms JsProof.Test262.SmStrictFormals.created
#print axioms JsProof.Test262.SmStrictFormals.engine
#print axioms JsProof.Test262.SmStrictFormals.site
#print axioms JsProof.Test262.SmStrictFormals.Executed
#print axioms JsProof.Test262.SmStrictFormals.executed
#print axioms JsProof.Test262.SmStrictFormals.does_not_inherit
#print axioms JsProof.Test262.SmStrictFormals.creates
#print axioms JsProof.Test262.SmStrictFormals.Builds
#print axioms JsProof.Test262.SmStrictFormals.builds_iff
#print axioms JsProof.Test262.SmStrictFormals.oracle
#print axioms JsProof.Test262.SmStrictFormals.Checked
#print axioms JsProof.Test262.SmStrictFormals.correct
#print axioms JsProof.Test262.SmStrictFormals.approved
#print axioms JsProof.Test262.SmStrictFormals.Runs
#print axioms JsProof.Test262.SmStrictFormals.approved_iff
#print axioms JsProof.Test262.SmStrictFormals.Pass
#print axioms JsProof.Test262.SmStrictFormals.verified
#print axioms JsProof.Test262.SmStrictFormals.Pass.replay
#print axioms JsProof.Test262.SmStrictFormals.Pass.every
