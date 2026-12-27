import Test262ArrayLines
import Test262Reflexivity

set_option backward.match.sparseCases false

namespace JsProof.Test262.ArrayLines
#print axioms JsProof.Test262.ArrayLines.comment_end
#print axioms JsProof.Test262.ArrayLines.escape_iff
#print axioms JsProof.Test262.ArrayLines.first_width
#print axioms JsProof.Test262.ArrayLines.second_offset
#print axioms JsProof.Test262.ArrayLines.lex_stages

-- Matching token lists include the original byte offsets and line flags.
theorem offsets :
    lexAll "x=1;// trailing comment\nx[0]=2;" =
    CallbackScripts.lexAll "x=1;// trailing comment\nx[0]=2;" := by kernel_rfl

theorem endComment :
    lexAll "'x'//unterminated quote \" and escape \\" =
    CallbackScripts.lexAll "'x'//unterminated quote \" and escape \\" := by kernel_rfl

theorem crlf :
    lexAll "x// hidden\r\ny//hidden\rz" =
    CallbackScripts.lexAll "x// hidden\r\ny//hidden\rz" := by kernel_rfl

theorem punctuation :
    lexAll "x=3;// +++ = /? *= ]['\\uZ \ny=-1;" =
    CallbackScripts.lexAll "x=3;// +++ = /? *= ]['\\uZ \ny=-1;" := by kernel_rfl

theorem surrogates :
    lexAll "x='\\uD83D\\uDE00';y='\\uD800';" =
    CallbackScripts.lexAll "x='\\uD83D\\uDE00';y='\\uD800';" := by kernel_rfl

theorem fixedHex :
    lexAll "x='\\x2f\\u{2f}';// //comment\ny=0;" =
    CallbackScripts.lexAll "x='\\x2f\\u{2f}';// //comment\ny=0;" := by kernel_rfl

theorem quoteSlash :
    lexAll "x='// \\' \" /*\\\\';//line\ny=\"//\";" =
    CallbackScripts.lexAll "x='// \\' \" /*\\\\';//line\ny=\"//\";" := by kernel_rfl

theorem boundary :
    lexAll "x=1;/* block\r\n//hidden */y=3;" =
    CallbackScripts.lexAll "x=1;/* block\r\n//hidden */y=3;" := by kernel_rfl

theorem continued :
    lexAll "x='a\\\r\nb';//tail\n y='b';" =
    CallbackScripts.lexAll "x='a\\\r\nb';//tail\n y='b';" := by kernel_rfl

theorem negativeZero :
    lexAll "x=-0;// line\ny=-0.25;" =
    CallbackScripts.lexAll "x=-0;// line\ny=-0.25;" := by kernel_rfl

theorem restrictedLF :
    lexAll "throw //hidden\nnew RangeError();" =
    CallbackScripts.lexAll "throw //hidden\nnew RangeError();" := by kernel_rfl

theorem restrictedCR :
    lexAll "return //hidden\r 1;" =
    CallbackScripts.lexAll "return //hidden\r 1;" := by kernel_rfl

theorem restrictedCRLF :
    lexAll "throw //hidden\r\nnew TypeError();" =
    CallbackScripts.lexAll "throw //hidden\r\nnew TypeError();" := by kernel_rfl

theorem malformedUnicode :
    lexAll "x='\\u0///';" =
    CallbackScripts.lexAll "x='\\u0///';" := by kernel_rfl

theorem malformedDigitEscape :
    lexAll "x='\\01';" =
    CallbackScripts.lexAll "x='\\01';" := by kernel_rfl

theorem badText :
    lexAll "x='x\n// y';" =
    CallbackScripts.lexAll "x='x\n// y';" := by kernel_rfl

theorem nonAsciiComment :
    lexAll "// α\ny=3;" =
    CallbackScripts.lexAll "// α\ny=3;" := by kernel_rfl

theorem nonAsciiText :
    lexAll "x='Ω';" =
    CallbackScripts.lexAll "x='Ω';" := by kernel_rfl

theorem commentBlocks :
    lexAll "return/*\n*/1;" =
    CallbackScripts.lexAll "return/*\n*/1;" := by kernel_rfl

theorem restrictedAcrossCut :
    lexAll "var y={get 0(){throw\n0;}};" =
    CallbackScripts.lexAll "var y={get 0(){throw\n0;}};" := by kernel_rfl

#print axioms JsProof.Test262.ArrayLines.offsets
#print axioms JsProof.Test262.ArrayLines.endComment
#print axioms JsProof.Test262.ArrayLines.crlf
#print axioms JsProof.Test262.ArrayLines.punctuation
#print axioms JsProof.Test262.ArrayLines.surrogates
#print axioms JsProof.Test262.ArrayLines.fixedHex
#print axioms JsProof.Test262.ArrayLines.quoteSlash
#print axioms JsProof.Test262.ArrayLines.boundary
#print axioms JsProof.Test262.ArrayLines.continued
#print axioms JsProof.Test262.ArrayLines.negativeZero
#print axioms JsProof.Test262.ArrayLines.restrictedLF
#print axioms JsProof.Test262.ArrayLines.restrictedCR
#print axioms JsProof.Test262.ArrayLines.restrictedCRLF
#print axioms JsProof.Test262.ArrayLines.malformedUnicode
#print axioms JsProof.Test262.ArrayLines.malformedDigitEscape
#print axioms JsProof.Test262.ArrayLines.badText
#print axioms JsProof.Test262.ArrayLines.nonAsciiComment
#print axioms JsProof.Test262.ArrayLines.nonAsciiText
#print axioms JsProof.Test262.ArrayLines.commentBlocks
#print axioms JsProof.Test262.ArrayLines.restrictedAcrossCut
end JsProof.Test262.ArrayLines
