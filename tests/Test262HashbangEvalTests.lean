import Test262HashbangEval
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.HashbangEval.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved

example : inspect "assert.sameValue(eval('#!hello'),undefined);" = some true := by kernel_rfl
example : inspect "assert.sameValue(eval('#!hello'),undefined);\nassert.sameValue((0,eval)('#!no\\u2028 9;'),9)\nassert.sameValue(eval('#!3\\n'),undefined);" = some true := by kernel_rfl
example : inspect "assert.sameValue(eval('\\uFEFF#!hello'),undefined);" = some false := by kernel_rfl
example : inspect "assert.sameValue(eval(' #!hello'),undefined);" = some false := by kernel_rfl
example : inspect "assert.sameValue(eval('\\n#!hello'),undefined);" = some false := by kernel_rfl
example : inspect "assert.sameValue(eval('\\x23\\u0021hello'),undefined);" = some true := by kernel_rfl
example : inspect "assert.sameValue(eval('\\\\u0023!hello'),undefined);" = some false := by kernel_rfl
example : inspect "assert.sameValue(eval('#!hello'),undefined);\nassert.sameValue((0,eval)('#!no\\u2028 9;'),8)\nassert.sameValue(eval('#!3\\n'),undefined);" = some false := by kernel_rfl
example : inspect "assert.sameValue(eval('#!hello'),undefined);\nassert.sameValue((eval)('#!no\\u2028 9;'),9)\nassert.sameValue(eval('#!3\\n'),undefined);" = none := by kernel_rfl
example : inspect "assert.sameValue(eval('#!hello'),undefined);\nassert.sameValue((0,eval)('#!no\\u2028 9;'),9) assert.sameValue(eval('#!3\\n'),undefined);" = none := by kernel_rfl
example : inspect "assert.sameValue(eval('#!hello'),undefined);\nassert.sameValue((0,eval)('#!no\\u2028 9;'),9)\nassert.sameValue(eval('#!3\\n#!'),undefined);" = some false := by kernel_rfl
example : inspect "assert.sameValue(eval('#!hello'),undefined);\nassert.sameValue((0,eval)('#!no\\u180e 9;'),9)\nassert.sameValue(eval('#!3\\n'),undefined);" = some false := by kernel_rfl
example : inspect "assert.sameValue(eval('#!hello'),undefined);\nassert.sameValue((0,eval)('#!no\\u2028 9; 1;'),9)\nassert.sameValue(eval('#!3\\n'),undefined);" = some false := by kernel_rfl
example : inspect "assert.sameValue(eval('#!hello'),undefined);assert.sameValue(eval('#!hello'),undefined);" = none := by kernel_rfl
example : inspect "assert.sameValue(eval('#!hello'),undefined);x();" = none := by kernel_rfl
example : inspect "assert.sameValue((0,eval)('\\x23! ok'),undefined);" = some true := by kernel_rfl
example : inspect "assert.sameValue((0,eval)('\\\\x23! ok'),undefined);" = some false := by kernel_rfl
example : inspect "assert.sameValue((0,eval)('\\uFEFF#!'),undefined);" = some false := by kernel_rfl

end JsProof.Test262.HashbangEval.Tests

#print axioms JsProof.Test262.HashbangEval.lex
#print axioms JsProof.Test262.HashbangEval.expression
#print axioms JsProof.Test262.HashbangEval.decode
#print axioms JsProof.Test262.HashbangEval.decoded
#print axioms JsProof.Test262.HashbangEval.code
#print axioms JsProof.Test262.HashbangEval.engine
#print axioms JsProof.Test262.HashbangEval.value
#print axioms JsProof.Test262.HashbangEval.execute
#print axioms JsProof.Test262.HashbangEval.Check
#print axioms JsProof.Test262.HashbangEval.Check.approved
#print axioms JsProof.Test262.HashbangEval.Check.Seen
#print axioms JsProof.Test262.HashbangEval.Check.seen
#print axioms JsProof.Test262.HashbangEval.Program
#print axioms JsProof.Test262.HashbangEval.approved
#print axioms JsProof.Test262.HashbangEval.Observed
#print axioms JsProof.Test262.HashbangEval.evaluated
#print axioms JsProof.Test262.HashbangEval.check
#print axioms JsProof.Test262.HashbangEval.parse
#print axioms JsProof.Test262.HashbangEval.Pass
#print axioms JsProof.Test262.HashbangEval.verified
#print axioms JsProof.Test262.HashbangEval.Pass.replay
