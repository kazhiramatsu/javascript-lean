import Test262ByteConversions
import Test262Reflexivity

set_option backward.match.sparseCases false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ByteConversions.Controls

theorem empty : parse none "var byteConversionValues={values:[],expected:{" = none := by kernel_rfl

theorem sparse : parse none "var byteConversionValues={values:[1,,3],expected:{" = none := by kernel_rfl

theorem computed : parse none "var byteConversionValues={values:[f()],expected:{" = none := by kernel_rfl

theorem missing_bracket : parse none "var byteConversionValues={values:[1,2,expected:{" = none := by kernel_rfl

theorem wrong_root : parse none "var other={values:[1],expected:{" = none := by kernel_rfl

theorem wrong_key : parse none "var byteConversionValues={expected:[1],values:{" = none := by kernel_rfl

theorem wrong_order : parse (some .int8) "Uint8:[1]," = none := by kernel_rfl

theorem trailing_assignment : parse (some .float64) "Float64:[1]}}; var other=0;" = none := by kernel_rfl

theorem masked_bracket : parse (some .int8) "Int8:[1//]," = none := by kernel_rfl

theorem masked_next : parse (some .int8) "Int8:[1], /*" = none := by kernel_rfl

theorem duplicated : parse (some .int8) "Int8:[1],Int8:[2]," = none := by kernel_rfl

theorem unary_effect : parse (some .float32) "Float32:[-x]," = none := by kernel_rfl

theorem string_value : parse (some .float64) "Float64:['5']}};" = none := by kernel_rfl

theorem object_value : parse (some .float16) "Float16:[{}]," = none := by kernel_rfl

theorem big_index : parse (some .float32) "Float32:[1n]," = none := by kernel_rfl

theorem wrong_end : parse (some .float64) "Float64:[1]," = none := by kernel_rfl

end JsProof.Test262.ByteConversions.Controls

#print axioms JsProof.Test262.ByteConversions.Controls.empty
#print axioms JsProof.Test262.ByteConversions.Controls.sparse
#print axioms JsProof.Test262.ByteConversions.Controls.computed
#print axioms JsProof.Test262.ByteConversions.Controls.missing_bracket
#print axioms JsProof.Test262.ByteConversions.Controls.wrong_root
#print axioms JsProof.Test262.ByteConversions.Controls.wrong_key
#print axioms JsProof.Test262.ByteConversions.Controls.wrong_order
#print axioms JsProof.Test262.ByteConversions.Controls.trailing_assignment
#print axioms JsProof.Test262.ByteConversions.Controls.masked_bracket
#print axioms JsProof.Test262.ByteConversions.Controls.masked_next
#print axioms JsProof.Test262.ByteConversions.Controls.duplicated
#print axioms JsProof.Test262.ByteConversions.Controls.unary_effect
#print axioms JsProof.Test262.ByteConversions.Controls.string_value
#print axioms JsProof.Test262.ByteConversions.Controls.object_value
#print axioms JsProof.Test262.ByteConversions.Controls.big_index
#print axioms JsProof.Test262.ByteConversions.Controls.wrong_end
