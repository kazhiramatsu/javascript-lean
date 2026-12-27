import Test262LongLiteral
import Test262Reflexivity

namespace JsProof.Test262.BinaryScript.LongLiteral.Tests

theorem clean : Plain " #$ABC~" := by unfold Plain; kernel_rfl
theorem quote_rejected : (bytes "a'b").all plainByte = false := by kernel_rfl
theorem slash_rejected : (bytes "a\\t").all plainByte = false := by kernel_rfl
theorem line_rejected : (bytes "\n").all plainByte = false := by kernel_rfl
theorem cr_rejected : (bytes "\r").all plainByte = false := by kernel_rfl
theorem utf8_fallback : (bytes "é").all plainByte = false := by kernel_rfl
theorem mismatch :
    check true [.declare "x" (some (.literal (.primitive (.text [65])))),
      .rejectIf (.binary (.equal true true) (.name "x") (.literal (.primitive (.text [66]))))
        (.literal .undef)] = false := by kernel_rfl

end JsProof.Test262.BinaryScript.LongLiteral.Tests

#print axioms JsProof.Values.Text.chunk_ascii
#print axioms JsProof.Test262.BinaryScript.LongLiteral.append
#print axioms JsProof.Test262.BinaryScript.LongLiteral.execute
#print axioms JsProof.Test262.BinaryScript.LongLiteral.pass
#print axioms JsProof.Test262.BinaryScript.LongLiteral.Tests.clean
#print axioms JsProof.Test262.BinaryScript.LongLiteral.Tests.quote_rejected
#print axioms JsProof.Test262.BinaryScript.LongLiteral.Tests.slash_rejected
#print axioms JsProof.Test262.BinaryScript.LongLiteral.Tests.line_rejected
#print axioms JsProof.Test262.BinaryScript.LongLiteral.Tests.cr_rejected
#print axioms JsProof.Test262.BinaryScript.LongLiteral.Tests.utf8_fallback
#print axioms JsProof.Test262.BinaryScript.LongLiteral.Tests.mismatch
