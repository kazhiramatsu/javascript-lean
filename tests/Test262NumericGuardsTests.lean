import Test262NumericGuards
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.NumericGuards.Tests

open JsProof.Values JsProof.Objects





def source (s : String) := ((lex s).toOption.bind parse).map approved
def rollbackCase := "if (parseFloat(\"12.345e+\") !== 12.345) {\n  throw new Test262Error(\"strict comparison failed for synthetic input: \" + (parseFloat(\"12.345e+\")));\n}"
example : source rollbackCase = some true := by kernel_rfl
def spaceCase := "if (parseFloat(\"\\u2002-.5e1tail\") !== parseFloat(\"-5\")) {\n  throw new Test262Error(\"strict comparison failed for synthetic input: \" + (parseFloat(\"\\u2002-.5e1tail\")));\n}\nassert.sameValue(parseFloat(\"\\u00a0\"),NaN);"
example : source spaceCase = some true := by kernel_rfl
def zeroCase := "if (parseFloat(\"-0.0\") !== 0) {\n  throw new Test262Error(\"strict comparison failed for synthetic input: \" + (parseFloat(\"-0.0\")));\n}"
example : source zeroCase = some true := by kernel_rfl
def limitCase := "if (parseFloat(\"-Infinity123\") !== Number.NEGATIVE_INFINITY) {\n  throw new Test262Error(\"strict comparison failed for synthetic input: \" + (parseFloat(\"-Infinity123\")));\n}"
example : source limitCase = some true := by kernel_rfl
example : source "if (parseFloat(\"+0\") !== -0) {\n  throw new Test262Error(\"strict comparison failed for synthetic input: \" + (parseFloat(\"+0\")));\n}" = some true := by kernel_rfl
example : source "if (parseFloat(\"NaN\") !== NaN) {\n  throw new Test262Error(\"strict comparison failed for synthetic input: \" + (parseFloat(\"NaN\")));\n}" = some false := by kernel_rfl
example : source "if (parseFloat(\"1e-\") !== 1e2) {\n  throw new Test262Error(\"strict comparison failed for synthetic input: \" + (parseFloat(\"1e-\")));\n}" = some false := by kernel_rfl
example : source "if (parseFloat(\"+Infinity\") !== Number.NEGATIVE_INFINITY) {\n  throw new Test262Error(\"strict comparison failed for synthetic input: \" + (parseFloat(\"+Infinity\")));\n}" = some false := by kernel_rfl
example : source "if (parseFloat(\"3\") !== parseFloat(\"4\")) {\n  throw new Test262Error(\"strict comparison failed for synthetic input: \" + (parseFloat(\"3\")));\n}" = some false := by kernel_rfl
example : source "if (parseFloat(\"\\u2002-.5e1tail\") !== parseFloat(\"-5\")) {\n  throw new Test262Error(\"strict comparison failed for synthetic input: \" + (parseFloat(\"\\u2002-.5e1tail\")));\n}assert.sameValue(parseFloat(\"\\u00a0\"),0);" = some false := by kernel_rfl
example : source "if (parseFloat(\"\\u2002-.5e1tail\") !== parseFloat(\"-5\")) {\n  throw new Test262Error(\"strict comparison failed for synthetic input: \" + (parseFloat(\"\\u2002-.5e1tail\")));\n}assert.sameValue(parseFloat(\"-0\"),0);" = some false := by kernel_rfl
example : source "if (parseFloat(\"12.345e+\") !== 12.345) {\n  throw\nnew Test262Error(\"strict comparison failed for synthetic input: \" + (parseFloat(\"12.345e+\")));\n}" = none := by kernel_rfl
example : source "if (parseFloat(\"12.345e+\") !== 12.345) {\n  throw/*\n*/new Test262Error(\"strict comparison failed for synthetic input: \" + (parseFloat(\"12.345e+\")));\n}" = none := by kernel_rfl
example : source "if (parseFloat(\"12.345e+\") !== 12.345) {\n  throw/*x*/new Test262Error(\"strict comparison failed for synthetic input: \" + (parseFloat(\"12.345e+\")));\n}" = some true := by kernel_rfl
example : source "if (parseFloat(\"12.345e+\") != 12.345) {\n  throw new Test262Error(\"strict comparison failed for synthetic input: \" + (parseFloat(\"12.345e+\")));\n}" = none := by kernel_rfl
example : source "if (parseFloat(\"12.345e+\") ! == 12.345) {\n  throw new Test262Error(\"strict comparison failed for synthetic input: \" + (parseFloat(\"12.345e+\")));\n}" = none := by kernel_rfl
example : source "if (parseFloat(\"12.345e+\") === 12.345) {\n  throw new Test262Error(\"strict comparison failed for synthetic input: \" + (parseFloat(\"12.345e+\")));\n}" = none := by kernel_rfl
example : source "if (parseFloat(\"12.345e+\") !=== 12.345) {\n  throw new Test262Error(\"strict comparison failed for synthetic input: \" + (parseFloat(\"12.345e+\")));\n}" = none := by kernel_rfl
example : source "if (parseFloat(\"12.345e+\") !== 12.345) {\n  throw new Test262Error(\"strict comparison failed for synthetic input: \" + (parseFloat(\"123\")));\n}" = none := by kernel_rfl
example : source "if (parseFloat(\"12.345e+\") !== 12.345) {\n  throw new Test262Error(\"strict comparison failed for synthetic input: \" + (parseFloat(\"12.345e+\")));\n" = none := by kernel_rfl
example : source "if (parseFloat(\"12.345e+\") !== 12.345) {\n  throw new Error(\"strict comparison failed for synthetic input: \" + (parseFloat(\"12.345e+\")));\n}" = none := by kernel_rfl
example : source "if (parseFloat(\"12.345e+\") !== 12.345) {\n  new Test262Error(\"strict comparison failed for synthetic input: \" + (parseFloat(\"12.345e+\")));\n}" = none := by kernel_rfl
example : source "if (parseInt(\"12.345e+\") !== 12.345) {\n  throw new Test262Error(\"strict comparison failed for synthetic input: \" + (parseFloat(\"12.345e+\")));\n}" = none := by kernel_rfl
example : source "if (parseFloat(\"12.345e+\") !== 12.345) {\n  throw new Test262Error(\"strict comparison failed for synthetic input: \" + (parseFloat(\"12.345e+\")))\n}" = none := by kernel_rfl
example : source "if (parseFloat(\"12.345e+\") !== 12.345) {\n  throw new Test262Error(\"strict comparison failed for synthetic input: \" + (parseFloat(\"12.345e+\")));\n};" = none := by kernel_rfl
example : source "if (parseFloat(\"12.345e+\") !== 12.345) {\n  throw new Test262Error(\"strict comparison failed for synthetic input: \" + (parseFloat(\"12.345e+\")));\n}assert.sameValue(parseFloat(\"\\u00a0\"),NaN);assert.sameValue(parseFloat(\"\\u00a0\"),NaN);" = none := by kernel_rfl
example : source "assert.sameValue(parseFloat(\"\\u00a0\"),NaN);" = none := by kernel_rfl
example : source "if (parseFloat(\"12.345e+\") !== 12.345) {\n  throw new Test262Error(\"strict comparison failed for synthetic input: \" + (parseFloat(\"12.345e+\")));\n}assert.sameValue(parseFloat(\"\\u00a0\"),NaN);x();" = none := by kernel_rfl
example : source "if (parseFloat(\"12.345e+\") !== 12.345) {\n  throw new Test262Error(\"strict comparison failed for synthetic input: \" + (parseFloat(\"12.345e+\")));\n}var parseFloat;" = none := by kernel_rfl


end JsProof.Test262.NumericGuards.Tests

#print axioms JsProof.Test262.NumericGuards.Tokens
#print axioms JsProof.Test262.NumericGuards.Program
#print axioms JsProof.Test262.NumericGuards.calls
#print axioms JsProof.Test262.NumericGuards.itinerary
#print axioms JsProof.Test262.NumericGuards.Strict
#print axioms JsProof.Test262.NumericGuards.Skips
#print axioms JsProof.Test262.NumericGuards.Passes
#print axioms JsProof.Test262.NumericGuards.skips_iff
#print axioms JsProof.Test262.NumericGuards.Skips.every
#print axioms JsProof.Test262.NumericGuards.never_nan
#print axioms JsProof.Test262.NumericGuards.Executes
#print axioms JsProof.Test262.NumericGuards.check
#print axioms JsProof.Test262.NumericGuards.Executes.exact
#print axioms JsProof.Test262.NumericGuards.Executes.every
#print axioms JsProof.Test262.NumericGuards.executes_iff
#print axioms JsProof.Test262.NumericGuards.approved
#print axioms JsProof.Test262.NumericGuards.Correct
#print axioms JsProof.Test262.NumericGuards.approved_iff
#print axioms JsProof.Test262.NumericGuards.lex
#print axioms JsProof.Test262.NumericGuards.Read.failure
#print axioms JsProof.Test262.NumericGuards.Read.branch
#print axioms JsProof.Test262.NumericGuards.Read.list
#print axioms JsProof.Test262.NumericGuards.parse
#print axioms JsProof.Test262.NumericGuards.Pass
#print axioms JsProof.Test262.NumericGuards.verified
#print axioms JsProof.Test262.NumericGuards.Pass.replay
#print axioms JsProof.Test262.NumericGuards.Pass.trace
