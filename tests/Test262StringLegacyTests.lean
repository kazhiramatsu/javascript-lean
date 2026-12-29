import Test262StringLegacy
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

namespace JsProof.Test262.StringLegacy.Tests


theorem zero : decode true [0] = some [0] := by kernel_rfl
theorem null_then_nine : decode false [0,9] = some [0,57] := by kernel_rfl
theorem low_triple : decode false [3,7,7,2] = some [255,50] := by kernel_rfl
theorem high_double : decode false [4,0,1,2] = some [32,49,50] := by kernel_rfl
theorem decimal_suffix : decode false [9,2,4] = some [57,50,52] := by kernel_rfl
theorem strict_octal : decode true [3,7] = none := by kernel_rfl
theorem strict_decimal : decode true [9] = none := by kernel_rfl
theorem strict_zero : decode true [0,8] = none := by kernel_rfl
theorem invalid_decimal : decode false [2,11] = none := by kernel_rfl
theorem continued : candidate ["// synthetic","assert.sameValue('\\107', '\\x47', 'G');",
    "assert.sameValue('\\477', '\\x277');",""] = true := by kernel_rfl
theorem wrong_width : candidate ["assert.sameValue('\\477', '\\u013f');"] = false := by kernel_rfl
theorem octal_letter : candidate ["assert.sameValue('\\123', '\\x53');"] = true := by kernel_rfl
theorem short : candidate ["assert.sameValue('\\33', '\\x1C');"] = false := by kernel_rfl
theorem bad_label : candidate ["assert.sameValue('\\33', '\\x1B', x);"] = false := by kernel_rfl
theorem unfinished : candidate ["assert.sameValue('\\40', '\\x20')"] = false := by kernel_rfl
theorem line_break : candidate ["//hide\u2028bad","assert.sameValue('\\21', '\\x11');"] = false := by kernel_rfl
theorem no_probes : candidate ["// only","",""] = false := by kernel_rfl
theorem strict_directive : candidate ["\"use strict\";","assert.sameValue('\\41', '!');"] = false := by kernel_rfl
theorem hidden_suffix : candidate ["assert.sameValue('\\40', ' ');other();"] = false := by kernel_rfl


theorem not_element : candidate ["// x ∉ set","assert.sameValue('\\41', '!');"] = true := by kernel_rfl
theorem narrow_space : line "// \u2009text" = some [] := by kernel_rfl
theorem paragraph : line "//hidden\u2029more()" = none := by kernel_rfl
theorem carriage : line "//hidden\rmore()" = none := by kernel_rfl
theorem newline : line "//hidden\nmore()" = none := by kernel_rfl

end JsProof.Test262.StringLegacy.Tests

#print axioms JsProof.Test262.StringLegacy.Digits
#print axioms JsProof.Test262.StringLegacy.peek
#print axioms JsProof.Test262.StringLegacy.peek_iff
#print axioms JsProof.Test262.StringLegacy.no_oct
#print axioms JsProof.Test262.StringLegacy.choose
#print axioms JsProof.Test262.StringLegacy.Rule
#print axioms JsProof.Test262.StringLegacy.chosen
#print axioms JsProof.Test262.StringLegacy.Rule.selection
#print axioms JsProof.Test262.StringLegacy.Rule.unique
#print axioms JsProof.Test262.StringLegacy.Rule.byte
#print axioms JsProof.Test262.StringLegacy.digits
#print axioms JsProof.Test262.StringLegacy.unitString
#print axioms JsProof.Test262.StringLegacy.decode
#print axioms JsProof.Test262.StringLegacy.Decoded
#print axioms JsProof.Test262.StringLegacy.decode_iff
#print axioms JsProof.Test262.StringLegacy.strict_iff
#print axioms JsProof.Test262.StringLegacy.digits_tail
#print axioms JsProof.Test262.StringLegacy.Rule.remaining
#print axioms JsProof.Test262.StringLegacy.ascii_tail
#print axioms JsProof.Test262.StringLegacy.Decoded.valid
#print axioms JsProof.Test262.StringLegacy.Input
#print axioms JsProof.Test262.StringLegacy.readDigits
#print axioms JsProof.Test262.StringLegacy.ReadDigits
#print axioms JsProof.Test262.StringLegacy.readDigits_iff
#print axioms JsProof.Test262.StringLegacy.Question
#print axioms JsProof.Test262.StringLegacy.stem
#print axioms JsProof.Test262.StringLegacy.skip
#print axioms JsProof.Test262.StringLegacy.skip_iff
#print axioms JsProof.Test262.StringLegacy.literal
#print axioms JsProof.Test262.StringLegacy.label
#print axioms JsProof.Test262.StringLegacy.read
#print axioms JsProof.Test262.StringLegacy.checked
#print axioms JsProof.Test262.StringLegacy.Assertion
#print axioms JsProof.Test262.StringLegacy.checked_iff
#print axioms JsProof.Test262.StringLegacy.Assertion.strict
#print axioms JsProof.Test262.StringLegacy.Assertion.nonsilent
#print axioms JsProof.Test262.StringLegacy.safe
#print axioms JsProof.Test262.StringLegacy.gap
#print axioms JsProof.Test262.StringLegacy.line
#print axioms JsProof.Test262.StringLegacy.Row
#print axioms JsProof.Test262.StringLegacy.row_iff
#print axioms JsProof.Test262.StringLegacy.join
#print axioms JsProof.Test262.StringLegacy.Sequence
#print axioms JsProof.Test262.StringLegacy.Sequence.every
#print axioms JsProof.Test262.StringLegacy.valid
#print axioms JsProof.Test262.StringLegacy.questions
#print axioms JsProof.Test262.StringLegacy.certified
#print axioms JsProof.Test262.StringLegacy.Source
#print axioms JsProof.Test262.StringLegacy.leaf
#print axioms JsProof.Test262.StringLegacy.concat
#print axioms JsProof.Test262.StringLegacy.candidate
#print axioms JsProof.Test262.StringLegacy.Pass
#print axioms JsProof.Test262.StringLegacy.pass_sloppy
#print axioms JsProof.Test262.StringLegacy.no_strict
#print axioms JsProof.Test262.StringLegacy.established
#print axioms JsProof.Test262.StringLegacy.Tests.zero
#print axioms JsProof.Test262.StringLegacy.Tests.null_then_nine
#print axioms JsProof.Test262.StringLegacy.Tests.low_triple
#print axioms JsProof.Test262.StringLegacy.Tests.high_double
#print axioms JsProof.Test262.StringLegacy.Tests.decimal_suffix
#print axioms JsProof.Test262.StringLegacy.Tests.strict_octal
#print axioms JsProof.Test262.StringLegacy.Tests.strict_decimal
#print axioms JsProof.Test262.StringLegacy.Tests.strict_zero
#print axioms JsProof.Test262.StringLegacy.Tests.invalid_decimal
#print axioms JsProof.Test262.StringLegacy.Tests.continued
#print axioms JsProof.Test262.StringLegacy.Tests.wrong_width
#print axioms JsProof.Test262.StringLegacy.Tests.octal_letter
#print axioms JsProof.Test262.StringLegacy.Tests.short
#print axioms JsProof.Test262.StringLegacy.Tests.bad_label
#print axioms JsProof.Test262.StringLegacy.Tests.unfinished
#print axioms JsProof.Test262.StringLegacy.Tests.line_break
#print axioms JsProof.Test262.StringLegacy.Tests.no_probes
#print axioms JsProof.Test262.StringLegacy.Tests.strict_directive
#print axioms JsProof.Test262.StringLegacy.Tests.hidden_suffix

#print axioms JsProof.Test262.StringLegacy.Tests.not_element
#print axioms JsProof.Test262.StringLegacy.Tests.narrow_space
#print axioms JsProof.Test262.StringLegacy.Tests.paragraph
#print axioms JsProof.Test262.StringLegacy.Tests.carriage
#print axioms JsProof.Test262.StringLegacy.Tests.newline
