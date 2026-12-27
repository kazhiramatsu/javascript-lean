import Test262ByteConversions
import Test262Reflexivity

set_option backward.match.sparseCases false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ByteConversions.Controls

def checked (f : Field) (x y : String) : Option Bool := do
  let xs ← parse none ("var byteConversionValues={values:[" ++ x ++ "],expected:{")
  let endOfTable := if f = .float64 then "]}};" else "],"
  let ys ← parse (some f) (f.name ++ ":[" ++ y ++ endOfTable)
  return check f xs ys

theorem signed_byte : checked .int8 "128,255,-1" "-128,-1,-1" = some true := by kernel_rfl

theorem signed_byte_wrong : checked .int8 "128,255,-1" "128,-1,-1" = some false := by kernel_rfl

theorem unsigned_byte : checked .uint8 "-1,256,1.9" "255,0,1" = some true := by kernel_rfl

theorem unsigned_byte_wrong : checked .uint8 "-1,256,1.9" "255,0,2" = some false := by kernel_rfl

theorem signed_word : checked .int16 "32768,-32769" "-32768,32767" = some true := by kernel_rfl

theorem signed_word_wrong : checked .int16 "32768,-32769" "32768,32767" = some false := by kernel_rfl

theorem unsigned_word : checked .uint16 "-32769,65536" "32767,0" = some true := by kernel_rfl

theorem unsigned_word_wrong : checked .uint16 "-32769,65536" "32767,-0" = some false := by kernel_rfl

theorem signed_double : checked .int32 "2147483648,-1.1" "-2147483648,-1" = some true := by kernel_rfl

theorem signed_double_wrong : checked .int32 "2147483648,-1.1" "2147483648,-1" = some false := by kernel_rfl

theorem unsigned_double : checked .uint32 "4294967296,-1" "0,4294967295" = some true := by kernel_rfl

theorem unsigned_double_wrong : checked .uint32 "4294967296,-1" "0,-1" = some false := by kernel_rfl

theorem clamp_tie : checked .clamped "0.5,1.5,2.5" "0,2,2" = some true := by kernel_rfl

theorem clamp_tie_wrong : checked .clamped "0.5,1.5,2.5" "0,2,3" = some false := by kernel_rfl

theorem clamp_limits : checked .clamped "NaN,Infinity,-Infinity,260" "0,255,0,255" = some true := by kernel_rfl

theorem clamp_limits_wrong : checked .clamped "NaN,Infinity,-Infinity,260" "0,255,0,4" = some false := by kernel_rfl

theorem clamp_subunit : checked .clamped "-1,0.50000001,254.8" "0,1,255" = some true := by kernel_rfl

theorem clamp_subunit_wrong : checked .clamped "-1,0.50000001,254.8" "0,0,255" = some false := by kernel_rfl

theorem round_half : checked .float16 "2049,2051" "2048,2052" = some true := by kernel_rfl

theorem round_half_wrong : checked .float16 "2049,2051" "2049,2051" = some false := by kernel_rfl

theorem half_overflows : checked .float16 "65504,65520" "65504,Infinity" = some true := by kernel_rfl

theorem half_overflows_wrong : checked .float16 "65504,65520" "65504,65504" = some false := by kernel_rfl

theorem half_subnormal : checked .float16 "2.9802322387695312e-8,2.980232238769532e-8" "0,5.960464477539063e-8" = some true := by kernel_rfl

theorem half_subnormal_wrong : checked .float16 "2.9802322387695312e-8,2.980232238769532e-8" "0,0" = some false := by kernel_rfl

theorem round_single : checked .float32 "16777217,16777219" "16777216,16777220" = some true := by kernel_rfl

theorem round_single_wrong : checked .float32 "16777217,16777219" "16777217,16777219" = some false := by kernel_rfl

theorem signed_zero : checked .float32 "-0,0" "-0,0" = some true := by kernel_rfl

theorem signed_zero_wrong : checked .float32 "-0,0" "0,0" = some false := by kernel_rfl

theorem signed_double_zero : checked .float64 "0,-0" "0,-0" = some true := by kernel_rfl

theorem signed_double_zero_wrong : checked .float64 "0,-0" "0,0" = some false := by kernel_rfl

theorem nonfinite : checked .float64 "Infinity,-Infinity,NaN" "Infinity,-Infinity,NaN" = some true := by kernel_rfl

theorem nonfinite_wrong : checked .float64 "Infinity,-Infinity,NaN" "Infinity,Infinity,NaN" = some false := by kernel_rfl

theorem missing_number : checked .float16 "undefined" "NaN" = some true := by kernel_rfl

theorem missing_number_wrong : checked .float16 "undefined" "0" = some false := by kernel_rfl

theorem missing_integer : checked .int32 "undefined" "0" = some true := by kernel_rfl

theorem missing_integer_wrong : checked .int32 "undefined" "NaN" = some false := by kernel_rfl

theorem zero_sign : checked .int8 "-0" "0" = some true := by kernel_rfl

theorem zero_sign_wrong : checked .int8 "-0" "-0" = some false := by kernel_rfl

theorem round_binary64 : checked .float64 "9007199254740993" "9007199254740992" = some true := by kernel_rfl

theorem round_binary64_wrong : checked .float64 "9007199254740993" "9007199254740994" = some false := by kernel_rfl

theorem short_column : checked .int16 "1,2" "1,2" = some true := by kernel_rfl

theorem short_column_wrong : checked .int16 "1,2" "1" = some false := by kernel_rfl

theorem long_column : checked .uint8 "1" "1" = some true := by kernel_rfl

theorem long_column_wrong : checked .uint8 "1" "1,2" = some false := by kernel_rfl

end JsProof.Test262.ByteConversions.Controls

#print axioms JsProof.Test262.ByteConversions.Controls.signed_byte
#print axioms JsProof.Test262.ByteConversions.Controls.signed_byte_wrong
#print axioms JsProof.Test262.ByteConversions.Controls.unsigned_byte
#print axioms JsProof.Test262.ByteConversions.Controls.unsigned_byte_wrong
#print axioms JsProof.Test262.ByteConversions.Controls.signed_word
#print axioms JsProof.Test262.ByteConversions.Controls.signed_word_wrong
#print axioms JsProof.Test262.ByteConversions.Controls.unsigned_word
#print axioms JsProof.Test262.ByteConversions.Controls.unsigned_word_wrong
#print axioms JsProof.Test262.ByteConversions.Controls.signed_double
#print axioms JsProof.Test262.ByteConversions.Controls.signed_double_wrong
#print axioms JsProof.Test262.ByteConversions.Controls.unsigned_double
#print axioms JsProof.Test262.ByteConversions.Controls.unsigned_double_wrong
#print axioms JsProof.Test262.ByteConversions.Controls.clamp_tie
#print axioms JsProof.Test262.ByteConversions.Controls.clamp_tie_wrong
#print axioms JsProof.Test262.ByteConversions.Controls.clamp_limits
#print axioms JsProof.Test262.ByteConversions.Controls.clamp_limits_wrong
#print axioms JsProof.Test262.ByteConversions.Controls.clamp_subunit
#print axioms JsProof.Test262.ByteConversions.Controls.clamp_subunit_wrong
#print axioms JsProof.Test262.ByteConversions.Controls.round_half
#print axioms JsProof.Test262.ByteConversions.Controls.round_half_wrong
#print axioms JsProof.Test262.ByteConversions.Controls.half_overflows
#print axioms JsProof.Test262.ByteConversions.Controls.half_overflows_wrong
#print axioms JsProof.Test262.ByteConversions.Controls.half_subnormal
#print axioms JsProof.Test262.ByteConversions.Controls.half_subnormal_wrong
#print axioms JsProof.Test262.ByteConversions.Controls.round_single
#print axioms JsProof.Test262.ByteConversions.Controls.round_single_wrong
#print axioms JsProof.Test262.ByteConversions.Controls.signed_zero
#print axioms JsProof.Test262.ByteConversions.Controls.signed_zero_wrong
#print axioms JsProof.Test262.ByteConversions.Controls.signed_double_zero
#print axioms JsProof.Test262.ByteConversions.Controls.signed_double_zero_wrong
#print axioms JsProof.Test262.ByteConversions.Controls.nonfinite
#print axioms JsProof.Test262.ByteConversions.Controls.nonfinite_wrong
#print axioms JsProof.Test262.ByteConversions.Controls.missing_number
#print axioms JsProof.Test262.ByteConversions.Controls.missing_number_wrong
#print axioms JsProof.Test262.ByteConversions.Controls.missing_integer
#print axioms JsProof.Test262.ByteConversions.Controls.missing_integer_wrong
#print axioms JsProof.Test262.ByteConversions.Controls.zero_sign
#print axioms JsProof.Test262.ByteConversions.Controls.zero_sign_wrong
#print axioms JsProof.Test262.ByteConversions.Controls.round_binary64
#print axioms JsProof.Test262.ByteConversions.Controls.round_binary64_wrong
#print axioms JsProof.Test262.ByteConversions.Controls.short_column
#print axioms JsProof.Test262.ByteConversions.Controls.short_column_wrong
#print axioms JsProof.Test262.ByteConversions.Controls.long_column
#print axioms JsProof.Test262.ByteConversions.Controls.long_column_wrong
