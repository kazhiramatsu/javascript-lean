import Test262MathHalf
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.MathHalf.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved

open JsProof.Test262.MathExact (compress)

def halfway : Number := .signed false ⟨0x3ff0020000000000,by decide⟩
def justAbove : Number := .signed false ⟨0x3ff0020000000001,by decide⟩
def successor : Number := .signed false ⟨0x3ff0040000000000,by decide⟩

example : compress .half halfway = Number.ofInt 1 := by kernel_rfl
example : compress .half justAbove = successor := by kernel_rfl
example : compress .single justAbove = halfway := by kernel_rfl
example : compress .half (compress .single justAbove) = Number.ofInt 1 := by kernel_rfl
example : agrees .half .undef (.number .nan) = true := by kernel_rfl
example : agrees .half (.number .negZero) (.number .posZero) = false := by kernel_rfl

example : inspect "var values=byteConversionValues.values;var expectedValues=byteConversionValues.expected.Float16;values.forEach(function(value,i){var expected=expectedValues[i];var result=Math.f16round(value);assert.sameValue(result,expected,'row='+value);});" = some true := by kernel_rfl
example : inspect "var values=byteConversionValues.values;var expectedValues=byteConversionValues.expected.Float32;values.forEach(function(value,i){var expected=expectedValues[i];var result=Math.fround(value);assert.sameValue(result,expected,'row='+value);});" = some true := by kernel_rfl
example : inspect "var values=byteConversionValues.values;var expectedValues=byteConversionValues.expected.Float32;values.forEach(function(value,i){var expected=expectedValues[i];var result=Math.f16round(value);assert.sameValue(result,expected,'row='+value);});" = some false := by kernel_rfl
example : inspect "var values=byteConversionValues.values;var expectedValues=byteConversionValues.expected.Float16;values.forEach(function(value,i){var expected=expectedValues[i];var result=Math.fround(value);assert.sameValue(result,expected,'row='+value);});" = some false := by kernel_rfl
example : inspect "var values=byteConversionValues.values;var expectedValues=byteConversionValues.expected.Float16;values.forEach(function(value,i){var expected=expectedValues[1];var result=Math.f16round(value);assert.sameValue(result,expected,'row='+value);});" = none := by kernel_rfl
example : inspect "var values=byteConversionValues.values;var expectedValues=byteConversionValues.expected.Float16;values.forEach(function(value,i){var expected=expectedValues[i];var result=Math.f16round(Math.fround(value));assert.sameValue(result,expected,'row='+value);});" = none := by kernel_rfl
example : inspect "var values=byteConversionValues.values;var expectedValues=byteConversionValues.expected.Float16;values.map(function(value,i){var expected=expectedValues[i];var result=Math.f16round(value);assert.sameValue(result,expected,'row='+value);});" = none := by kernel_rfl
example : inspect "var values=byteConversionValues.values;var expectedValues=byteConversionValues.expected.Float16;values.forEach(function(value,i){var expected=expectedValues[i];var result=Math.f16round(value);assert.sameValue(result,expected,'row='+i);});" = none := by kernel_rfl
example : inspect "var values=byteConversionValues.values;var expectedValues=byteConversionValues.expected.Float16;values.forEach(function(i,value){var expected=expectedValues[i];var result=Math.f16round(value);assert.sameValue(result,expected,'row='+value);});" = none := by kernel_rfl
example : inspect "var values=byteConversionValues.values;var expectedValues=byteConversionValues.expected.Float16;values.forEach(function(value,i){var expected=expectedValues[i];var result=Math.f16round(value);assert.sameValue(expected,result,'row='+value);});" = none := by kernel_rfl

end JsProof.Test262.MathHalf.Tests

#print axioms JsProof.Test262.MathHalf.field
#print axioms JsProof.Test262.MathHalf.encode
#print axioms JsProof.Test262.MathHalf.decode
#print axioms JsProof.Test262.MathHalf.row_result
#print axioms JsProof.Test262.MathHalf.converted
#print axioms JsProof.Test262.MathHalf.Checked
#print axioms JsProof.Test262.MathHalf.checked
#print axioms JsProof.Test262.MathHalf.agrees
#print axioms JsProof.Test262.MathHalf.agrees_of_row
#print axioms JsProof.Test262.MathHalf.Program
#print axioms JsProof.Test262.MathHalf.approved
#print axioms JsProof.Test262.MathHalf.Observation
#print axioms JsProof.Test262.MathHalf.body
#print axioms JsProof.Test262.MathHalf.Visits
#print axioms JsProof.Test262.MathHalf.Visits.traversed
#print axioms JsProof.Test262.MathHalf.Visits.count
#print axioms JsProof.Test262.MathHalf.visit
#print axioms JsProof.Test262.MathHalf.Executed
#print axioms JsProof.Test262.MathHalf.Runs
#print axioms JsProof.Test262.MathHalf.approved_iff
#print axioms JsProof.Test262.MathHalf.Tokens
#print axioms JsProof.Test262.MathHalf.lex
#print axioms JsProof.Test262.MathHalf.take
#print axioms JsProof.Test262.MathHalf.column
#print axioms JsProof.Test262.MathHalf.method
#print axioms JsProof.Test262.MathHalf.parse
#print axioms JsProof.Test262.MathHalf.Pass
#print axioms JsProof.Test262.MathHalf.verified
#print axioms JsProof.Test262.MathHalf.Pass.replay
