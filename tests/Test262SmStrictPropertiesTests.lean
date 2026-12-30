import Test262SmStrictProperties
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.SmStrictProperties.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved

example : inspect "assert.sameValue(testLenientAndStrict(\"({u:2,u:3})\",parsesSuccessfully,parsesSuccessfully),true);" = some true := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"({v:9, \\\"v\\\":4})\",parsesSuccessfully,parsesSuccessfully),true);" = some true := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"({'x':1, 'x':8})\",parsesSuccessfully,parsesSuccessfully),true);" = some true := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"({2:2, '2':6})\",parsesSuccessfully,parsesSuccessfully),true);" = some true := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"({15e-1:2,1.5:4})\",parsesSuccessfully,parsesSuccessfully),true);" = some true := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"({2.5:7,2.50:3})\",parsesSuccessfully,parsesSuccessfully),true);" = some true := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"({1e+10:2,3.141592653:4})\",parsesSuccessfully,parsesSuccessfully),true);" = some true := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"({6.02214e23:1,602214e18:2})\",parsesSuccessfully,parsesSuccessfully),true);" = some true := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"({get y(){},set y(q){}})\",parsesSuccessfully,parsesSuccessfully),true);" = some true := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"({get w(){},w:1})\",parsesSuccessfully,parsesSuccessfully),true);" = some true := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"({set w(q){},w:1})\",parsesSuccessfully,parsesSuccessfully),true);" = some true := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"({set 2(q){},'2':2})\",parsesSuccessfully,parsesSuccessfully),true);" = some true := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"({'3':2,get 3(){}})\",parsesSuccessfully,parsesSuccessfully),true);" = some true := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"({get x(){},get x(){}})\",parsesSuccessfully,parsesSuccessfully),true);" = some true := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"({set x(q){}, set x(q){}})\",parsesSuccessfully,parsesSuccessfully),true);" = some true := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"({__proto__:1,get __proto__(){}})\",parsesSuccessfully,parsesSuccessfully),true);" = some true := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"({set __proto__(q){},__proto__:2,})\",parsesSuccessfully,parsesSuccessfully),true);" = some true := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"({get __proto__(){},set '__proto__'(q){}})\",parsesSuccessfully,parsesSuccessfully),true);" = some true := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"({__proto__:9,['__proto__']:8})\",parsesSuccessfully,parsesSuccessfully),true);" = some true := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"({get:1,set:1})\",parsesSuccessfully,parsesSuccessfully),true);" = some true := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"({default:2,const:3})\",parsesSuccessfully,parsesSuccessfully),true);" = some true := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"({__proto__:1,__proto__:2})\",parsesSuccessfully,parsesSuccessfully),true);" = some false := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"({x:1,y:8,x:2})\",parseRaisesException(SyntaxError),parseRaisesException(SyntaxError)),true);" = some false := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"({x:1,0x7:2})\",parseRaisesException(SyntaxError),parseRaisesException(SyntaxError)),true);" = some false := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"({1.2e:1})\",parseRaisesException(SyntaxError),parseRaisesException(SyntaxError)),true);" = some false := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"({0.4e+:1})\",parseRaisesException(SyntaxError),parseRaisesException(SyntaxError)),true);" = some false := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"({1.4.5:1})\",parseRaisesException(SyntaxError),parseRaisesException(SyntaxError)),true);" = some false := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"({15e-1a:2})\",parseRaisesException(SyntaxError),parseRaisesException(SyntaxError)),true);" = some false := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"({set x(){}})\",parseRaisesException(SyntaxError),parseRaisesException(SyntaxError)),true);" = some false := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"({get x(q){}})\",parseRaisesException(SyntaxError),parseRaisesException(SyntaxError)),true);" = some false := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"({get x(){ fail(); }})\",parseRaisesException(SyntaxError),parseRaisesException(SyntaxError)),true);" = some false := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"({x:2,,})\",parseRaisesException(SyntaxError),parseRaisesException(SyntaxError)),true);" = some false := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"({__proto__:1,'__proto__':2})\",parseRaisesException(SyntaxError),parseRaisesException(SyntaxError)),true);" = some true := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"({x:2,__proto__:4,z:3,\\\"__pr\\\\u006fto__\\\":7})\",parseRaisesException(SyntaxError),parseRaisesException(SyntaxError)),true);" = some true := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"({0.5e+9999:1})\",parsesSuccessfully,parsesSuccessfully),true);" = some false := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"({x:3})\",completesNormally,completesNormally),true);" = some false := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"({u:2,u:3})\",parsesSuccessfully,parsesSuccessfully),true);;" = none := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"({'q':2})\",parsesSuccessfully,parseRaisesException(SyntaxError)),true);" = some false := by kernel_rfl

end JsProof.Test262.SmStrictProperties.Tests

#print axioms JsProof.Test262.SmStrictProperties.proto
#print axioms JsProof.Test262.SmStrictProperties.notNumeric
#print axioms JsProof.Test262.SmStrictProperties.disjoint
#print axioms JsProof.Test262.SmStrictProperties.Key
#print axioms JsProof.Test262.SmStrictProperties.Key.bounded
#print axioms JsProof.Test262.SmStrictProperties.Key.Safe
#print axioms JsProof.Test262.SmStrictProperties.bounded_iff
#print axioms JsProof.Test262.SmStrictProperties.Definition
#print axioms JsProof.Test262.SmStrictProperties.Item
#print axioms JsProof.Test262.SmStrictProperties.Item.isProto
#print axioms JsProof.Test262.SmStrictProperties.special
#print axioms JsProof.Test262.SmStrictProperties.special_iff
#print axioms JsProof.Test262.SmStrictProperties.repeated
#print axioms JsProof.Test262.SmStrictProperties.Duplicate
#print axioms JsProof.Test262.SmStrictProperties.hasSpecial
#print axioms JsProof.Test262.SmStrictProperties.repeated_iff
#print axioms JsProof.Test262.SmStrictProperties.safe
#print axioms JsProof.Test262.SmStrictProperties.Safe
#print axioms JsProof.Test262.SmStrictProperties.safe_iff
#print axioms JsProof.Test262.SmStrictProperties.accessor
#print axioms JsProof.Test262.SmStrictProperties.lex
#print axioms JsProof.Test262.SmStrictProperties.scheme
#print axioms JsProof.Test262.SmStrictProperties.piece
#print axioms JsProof.Test262.SmStrictProperties.Program
#print axioms JsProof.Test262.SmStrictProperties.parse
#print axioms JsProof.Test262.SmStrictProperties.key
#print axioms JsProof.Test262.SmStrictProperties.define
#print axioms JsProof.Test262.SmStrictProperties.fields
#print axioms JsProof.Test262.SmStrictProperties.object
#print axioms JsProof.Test262.SmStrictProperties.decode
#print axioms JsProof.Test262.SmStrictProperties.raw
#print axioms JsProof.Test262.SmStrictProperties.analyze
#print axioms JsProof.Test262.SmStrictProperties.Parsed
#print axioms JsProof.Test262.SmStrictProperties.analyzed
#print axioms JsProof.Test262.SmStrictProperties.oracle
#print axioms JsProof.Test262.SmStrictProperties.Checked
#print axioms JsProof.Test262.SmStrictProperties.correct
#print axioms JsProof.Test262.SmStrictProperties.approved
#print axioms JsProof.Test262.SmStrictProperties.Runs
#print axioms JsProof.Test262.SmStrictProperties.approved_iff
#print axioms JsProof.Test262.SmStrictProperties.Pass
#print axioms JsProof.Test262.SmStrictProperties.verified
#print axioms JsProof.Test262.SmStrictProperties.Pass.replay
