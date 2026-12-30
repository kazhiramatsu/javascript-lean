import Test262SmStrictLegacy
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.SmStrictLegacy.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved

example : forbidden [0] = some false := by kernel_rfl
example : forbidden [0,0] = some true := by kernel_rfl
example : forbidden [0,8] = some true := by kernel_rfl
example : StringLegacy.decode false [0,8] = some [0,56] := by kernel_rfl
example : StringLegacy.decode false [2,2,2] = some [146] := by kernel_rfl
example : (inner (GeneratorMeta.ascii "function invalid(){'\\222\\8';'use strict';}")).map
    (Sequence.invalid false) = some true := by kernel_rfl
example : (inner (GeneratorMeta.ascii "function f(){'use strict'\n 0755}")).map
    (Sequence.invalid false) = some true := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"0073\",parsesSuccessfully,parseRaisesException(SyntaxError)),true);" = some true := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"\\\"\\\\08\\\"\",parsesSuccessfully,parseRaisesException(SyntaxError)),true);" = some true := by kernel_rfl
example : inspect "assert.sameValue(parsesSuccessfully(\"function f(){'use strict';}; 007\"),true);" = some true := by kernel_rfl
example : inspect "assert.sameValue(parseRaisesException(SyntaxError)(\"function f(){'use strict'; 007}\"),true);" = some true := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"\\\"\\\\0\\\"\",parsesSuccessfully,parsesSuccessfully),true);" = some true := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"\\\"\\\\0x\\\"\",parsesSuccessfully,parsesSuccessfully),true);" = some true := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"\\\"\\\\00\\\"\",parsesSuccessfully,parseRaisesException(SyntaxError)),true);" = some true := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"\\\"\\\\011\\\"\",parsesSuccessfully,parseRaisesException(SyntaxError)),true);" = some true := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"\\\"\\\\8\\\"\",parsesSuccessfully,parseRaisesException(SyntaxError)),true);" = some true := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"\\\"\\\\2\\\\8\\\"\",parsesSuccessfully,parseRaisesException(SyntaxError)),true);" = some true := by kernel_rfl
example : inspect "assert.sameValue(parseRaisesException(SyntaxError)(\"\\\"\\\\42\\\"; 'use strict';\"),true);" = some true := by kernel_rfl
example : inspect "assert.sameValue(parsesSuccessfully(\"5;\\\"\\\\42\\\"; 'use strict';\"),true);" = some true := by kernel_rfl
example : inspect "assert.sameValue(parsesSuccessfully(\";\\\"\\\\42\\\"; 'use strict';\"),true);" = some true := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"\\\"\\\\08\\\"\",parsesSuccessfully,parsesSuccessfully),true);" = some false := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"\\\"\\\\0\\\"\",parsesSuccessfully,parseRaisesException(SyntaxError)),true);" = some false := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"0\",parsesSuccessfully,parseRaisesException(SyntaxError)),true);" = some false := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"088\",parsesSuccessfully,parseRaisesException(SyntaxError)),true);" = some false := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"010x\",parsesSuccessfully,parseRaisesException(SyntaxError)),true);" = some false := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"010.1\",parsesSuccessfully,parseRaisesException(SyntaxError)),true);" = some false := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"0o10\",parsesSuccessfully,parseRaisesException(SyntaxError)),true);" = some false := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"\\\"\\\\x2\\\"\",parsesSuccessfully,parseRaisesException(SyntaxError)),true);" = some false := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"\\\"\\\\008\",parsesSuccessfully,parseRaisesException(SyntaxError)),true);" = some false := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict(\"0_10\",parsesSuccessfully,parseRaisesException(SyntaxError)),true);" = some false := by kernel_rfl
example : inspect "assert.sameValue(parseRaisesException(SyntaxError)(\"function g(){'use strict';}; 0700\"),true);" = some false := by kernel_rfl

end JsProof.Test262.SmStrictLegacy.Tests

#print axioms JsProof.Test262.SmStrictLegacy.Input
#print axioms JsProof.Test262.SmStrictLegacy.decimal
#print axioms JsProof.Test262.SmStrictLegacy.maximal
#print axioms JsProof.Test262.SmStrictLegacy.forbidden
#print axioms JsProof.Test262.SmStrictLegacy.forbidden_iff
#print axioms JsProof.Test262.SmStrictLegacy.ordinary_iff
#print axioms JsProof.Test262.SmStrictLegacy.escapes
#print axioms JsProof.Test262.SmStrictLegacy.octal
#print axioms JsProof.Test262.SmStrictLegacy.piece
#print axioms JsProof.Test262.SmStrictLegacy.scheme
#print axioms JsProof.Test262.SmStrictLegacy.tokens
#print axioms JsProof.Test262.SmStrictLegacy.Spelled
#print axioms JsProof.Test262.SmStrictLegacy.spelled
#print axioms JsProof.Test262.SmStrictLegacy.Atom
#print axioms JsProof.Test262.SmStrictLegacy.Sequence
#print axioms JsProof.Test262.SmStrictLegacy.Atom.legacy
#print axioms JsProof.Test262.SmStrictLegacy.Atom.item
#print axioms JsProof.Test262.SmStrictLegacy.Sequence.items
#print axioms JsProof.Test262.SmStrictLegacy.Sequence.mode
#print axioms JsProof.Test262.SmStrictLegacy.Sequence.legal
#print axioms JsProof.Test262.SmStrictLegacy.Admissible
#print axioms JsProof.Test262.SmStrictLegacy.legal_iff
#print axioms JsProof.Test262.SmStrictLegacy.Sequence.invalid
#print axioms JsProof.Test262.SmStrictLegacy.wrong_iff
#print axioms JsProof.Test262.SmStrictLegacy.retrospective
#print axioms JsProof.Test262.SmStrictLegacy.stops
#print axioms JsProof.Test262.SmStrictLegacy.sibling
#print axioms JsProof.Test262.SmStrictLegacy.readAtom
#print axioms JsProof.Test262.SmStrictLegacy.readSequence
#print axioms JsProof.Test262.SmStrictLegacy.sequence
#print axioms JsProof.Test262.SmStrictLegacy.inner
#print axioms JsProof.Test262.SmStrictLegacy.Decoded
#print axioms JsProof.Test262.SmStrictLegacy.decoded_iff
#print axioms JsProof.Test262.SmStrictLegacy.lex
#print axioms JsProof.Test262.SmStrictLegacy.Program
#print axioms JsProof.Test262.SmStrictLegacy.parse
#print axioms JsProof.Test262.SmStrictLegacy.oracle
#print axioms JsProof.Test262.SmStrictLegacy.Checked
#print axioms JsProof.Test262.SmStrictLegacy.valid_iff
#print axioms JsProof.Test262.SmStrictLegacy.correct
#print axioms JsProof.Test262.SmStrictLegacy.approved
#print axioms JsProof.Test262.SmStrictLegacy.Runs
#print axioms JsProof.Test262.SmStrictLegacy.approved_iff
#print axioms JsProof.Test262.SmStrictLegacy.Pass
#print axioms JsProof.Test262.SmStrictLegacy.verified
#print axioms JsProof.Test262.SmStrictLegacy.Pass.replay
