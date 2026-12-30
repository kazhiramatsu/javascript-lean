import Test262AnnexEscapeScalar
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.AnnexEscapeScalar.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved

example : inspect "assert.sameValue(unescape(-1n),\"-1\");\nassert.sameValue(unescape(1n),\"1\");\n" = some true := by kernel_rfl
example : inspect "assert.sameValue(unescape(0),\"0\");\nassert.sameValue(unescape(-0),\"0\");\n" = some true := by kernel_rfl
example : inspect "assert.sameValue(unescape(null),\"null\");\nassert.sameValue(unescape(true),\"true\");\nassert.sameValue(unescape(false),\"false\");\n" = some true := by kernel_rfl
example : inspect "assert.sameValue(escape(undefined),\"undefined\");\nassert.sameValue(escape(),\"undefined\");\n" = some true := by kernel_rfl
example : inspect "assert.sameValue(unescape(NaN),\"NaN\");\nassert.sameValue(unescape(Number.NEGATIVE_INFINITY),\"-Infinity\");\nassert.sameValue(unescape(Number.POSITIVE_INFINITY),\"Infinity\");\n" = some true := by kernel_rfl
example : inspect "assert.sameValue(unescape(1),\"1\");\n" = some true := by kernel_rfl
example : inspect "assert.sameValue(unescape(1n),\"1n\");\n" = some false := by kernel_rfl
example : inspect "assert.sameValue(unescape(0),\"-0\");\n" = some false := by kernel_rfl
example : inspect "assert.sameValue(unescape(-0),\"-0\");\n" = some false := by kernel_rfl
example : inspect "assert.sameValue(unescape(Number.NEGATIVE_INFINITY),\"Infinity\");\n" = some false := by kernel_rfl
example : inspect "assert.sameValue(unescape(),\"null\");\n" = some false := by kernel_rfl
example : inspect "assert.sameValue(unescape(1 n),\"1\");\n" = none := by kernel_rfl
example : inspect "assert.sameValue(unescape(Number.POSITIVE_INF),\"Infinity\");\n" = none := by kernel_rfl
example : inspect "assert.sameValue(unescape(),\"undefined\");\noops();" = none := by kernel_rfl
example : inspect "assert.sameValue(unescape(1),\"1\");\nassert.sameValue(escape(-1n),\"-1\");\n" = none := by kernel_rfl
example : inspect "assert.sameValue(unescape(2n),\"2\");\n" = none := by kernel_rfl

end JsProof.Test262.AnnexEscapeScalar.Tests

#print axioms JsProof.Test262.AnnexEscapeScalar.Argument
#print axioms JsProof.Test262.AnnexEscapeScalar.Argument.datum
#print axioms JsProof.Test262.AnnexEscapeScalar.Argument.args
#print axioms JsProof.Test262.AnnexEscapeScalar.argument
#print axioms JsProof.Test262.AnnexEscapeScalar.constant
#print axioms JsProof.Test262.AnnexEscapeScalar.number
#print axioms JsProof.Test262.AnnexEscapeScalar.realm
#print axioms JsProof.Test262.AnnexEscapeScalar.Read
#print axioms JsProof.Test262.AnnexEscapeScalar.Resolves
#print axioms JsProof.Test262.AnnexEscapeScalar.resolves
#print axioms JsProof.Test262.AnnexEscapeScalar.codec
#print axioms JsProof.Test262.AnnexEscapeScalar.flat
#print axioms JsProof.Test262.AnnexEscapeScalar.Argument.display
#print axioms JsProof.Test262.AnnexEscapeScalar.coerced
#print axioms JsProof.Test262.AnnexEscapeScalar.signed_zero
#print axioms JsProof.Test262.AnnexEscapeScalar.lex
#print axioms JsProof.Test262.AnnexEscapeScalar.Row
#print axioms JsProof.Test262.AnnexEscapeScalar.Program
#print axioms JsProof.Test262.AnnexEscapeScalar.operand
#print axioms JsProof.Test262.AnnexEscapeScalar.statement
#print axioms JsProof.Test262.AnnexEscapeScalar.remaining
#print axioms JsProof.Test262.AnnexEscapeScalar.read
#print axioms JsProof.Test262.AnnexEscapeScalar.parse
#print axioms JsProof.Test262.AnnexEscapeScalar.Row.ok
#print axioms JsProof.Test262.AnnexEscapeScalar.approved
#print axioms JsProof.Test262.AnnexEscapeScalar.Observed
#print axioms JsProof.Test262.AnnexEscapeScalar.observed_iff
#print axioms JsProof.Test262.AnnexEscapeScalar.each
#print axioms JsProof.Test262.AnnexEscapeScalar.Effects
#print axioms JsProof.Test262.AnnexEscapeScalar.approved_iff
#print axioms JsProof.Test262.AnnexEscapeScalar.Pass
#print axioms JsProof.Test262.AnnexEscapeScalar.verified
#print axioms JsProof.Test262.AnnexEscapeScalar.Pass.replay
