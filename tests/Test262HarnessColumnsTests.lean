import Test262HarnessColumns
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.HarnessColumns.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved

example : inspect "var values=byteConversionValues.values;\nvar expected=byteConversionValues.expected;\nassert(values.length>55);\nassert.sameValue(values.length,expected.Float16.length,'included now');\nassert.sameValue(values.length,expected.Int32.length,'signed');" = some true := by kernel_rfl
example : inspect "var values=byteConversionValues.values;\nvar expected=byteConversionValues.expected;\nassert(values.length>56);\nassert.sameValue(values.length,expected.Float16.length,'included now');\nassert.sameValue(values.length,expected.Int32.length,'signed');" = some false := by kernel_rfl
example : inspect "var values=byteConversionValues.values;\nvar expected=byteConversionValues.expected;\nassert(values.length>0);\nassert.sameValue(values.length,expected.Float16.length,'included now');\nassert.sameValue(values.length,expected.Int32.length,'signed');" = some true := by kernel_rfl
example : inspect "var values=byteConversionValues.values;\nvar expected=byteConversionValues.expected;\nassert(values.length>55);\nassert.sameValue(values.length,expected.F16.length,'included now');\nassert.sameValue(values.length,expected.Int32.length,'signed');" = none := by kernel_rfl
example : inspect "var values=byteConversionValues.values;\nvar expected=byteConversionValues.expected;\nassert(values.length>55);\nassert.sameValue(values.length,expected.Float16.length,'included now');\nassert.sameValue(values.length,values.Int32.length,'signed');" = none := by kernel_rfl
example : inspect "var values=byteConversionValues.values;\nvar expected=byteConversionValues.expected;\nassert(values.length>55);\n" = some false := by kernel_rfl
example : inspect "var values=byteConversionValues.values;\nvar expected=byteConversionValues.expected;\nassert(values.length<55);\nassert.sameValue(values.length,expected.Float16.length,'included now');\nassert.sameValue(values.length,expected.Int32.length,'signed');" = none := by kernel_rfl
example : inspect "var values=byteConversionValues.values;\nvar expected=byteConversionValues.expected;\nassert(values.length>55);\nassert.sameValue(values.length,expected.Float16.length,'included now');\nassert.sameValue(values.length,expected.Int32.length,'signed');x;" = none := by kernel_rfl

end JsProof.Test262.HarnessColumns.Tests

#print axioms JsProof.Test262.HarnessColumns.lex
#print axioms JsProof.Test262.HarnessColumns.Program
#print axioms JsProof.Test262.HarnessColumns.lookup
#print axioms JsProof.Test262.HarnessColumns.queries
#print axioms JsProof.Test262.HarnessColumns.parse
#print axioms JsProof.Test262.HarnessColumns.Observed
#print axioms JsProof.Test262.HarnessColumns.measured
#print axioms JsProof.Test262.HarnessColumns.Runs
#print axioms JsProof.Test262.HarnessColumns.approved
#print axioms JsProof.Test262.HarnessColumns.approved_iff
#print axioms JsProof.Test262.HarnessColumns.Pass
#print axioms JsProof.Test262.HarnessColumns.verified
#print axioms JsProof.Test262.HarnessColumns.Pass.replay
