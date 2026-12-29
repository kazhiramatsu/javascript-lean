import Test262UriBits
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.UriBits.Tests

open JsProof.Values

open JsProof.Test262.Runtime
open JsProof.Test262.Compound.ArithmeticNumber (run)

def symbols (s : String) : Option (List Lexeme) := (lex s).toOption.map (List.map Token.lexeme)

example : symbols "0x400 / 0x40" = some [.number 1024,.word "/",.number 64] := by kernel_rfl
example : symbols "0x1C0000&0x3f" = some [.number 1835008,.word "&",.number 63] := by kernel_rfl
example : symbols "0x10000 >> 10" = some [.number 65536,.word ">>",.number 10] := by kernel_rfl
example : symbols "A===B && 0xF4>=b" =
    some [.word "A",.same,.word "B",.both,.number 244,.word ">=",.word "b"] := by kernel_rfl
example : symbols "1/* / */ / 2 //x" = some [.number 1,.word "/",.number 2] := by kernel_rfl
example : symbols "0x1G" = none := by kernel_rfl
example : symbols "0x00F0x" = none := by kernel_rfl
example : symbols "0x123456a" = none := by kernel_rfl
example : symbols "0x123456$" = none := by kernel_rfl
example : symbols "01" = none := by kernel_rfl
example : symbols "a/=0xFF" = none := by kernel_rfl
example : symbols "a>>>10" = none := by kernel_rfl
example : symbols "a> >10" = some [.word "a",.word ">",.word ">",.number 10] := by kernel_rfl
example : symbols "a&=0xFF" = none := by kernel_rfl
example : symbols "a/*" = none := by kernel_rfl
example : mask 0 6 = 0x3F := by kernel_rfl
example : mask 6 5 = 0x07C0 := by kernel_rfl
example : mask 6 6 = 0x0FC0 := by kernel_rfl
example : mask 12 4 = 0xF000 := by kernel_rfl
example : mask 12 6 = 0x3F000 := by kernel_rfl
example : mask 18 3 = 0x1C0000 := by kernel_rfl
example : Extract 0x10FFFF 0x1C0000 18 4 :=
  extracted (n:=0x10FFFF) (off:=18) (width:=3) (by decide) (by decide)
example : Extract 0x1F600 0x0FC0 6 24 :=
  extracted (n:=0x1F600) (off:=6) (width:=6) (by decide) (by decide)
example : run (.ofNat 0x10FFFF) (.ofNat 10) .shr = some (.ofNat 1087) :=
  arithmetic_shift (by decide) (by decide)
example : run (.ofNat 0) (.ofNat 64) .div = some (.ofNat 0) :=
  divide (by decide) (by decide) (by decide) rfl
example : run (.ofNat 0xD800) (.ofNat 0xD800) .sub = some Number.posZero :=
  subtract (by decide) (by decide)


end JsProof.Test262.UriBits.Tests

#print axioms JsProof.Test262.UriBits.bit
#print axioms JsProof.Test262.UriBits.field
#print axioms JsProof.Test262.UriBits.shifted
#print axioms JsProof.Test262.UriBits.mod_div
#print axioms JsProof.Test262.UriBits.zeros_above
#print axioms JsProof.Test262.UriBits.low_bit
#print axioms JsProof.Test262.UriBits.zeros_below
#print axioms JsProof.Test262.UriBits.shifted_bit
#print axioms JsProof.Test262.UriBits.bit_div
#print axioms JsProof.Test262.UriBits.width_bound
#print axioms JsProof.Test262.UriBits.window
#print axioms JsProof.Test262.UriBits.lowMask
#print axioms JsProof.Test262.UriBits.mask
#print axioms JsProof.Test262.UriBits.predecessor
#print axioms JsProof.Test262.UriBits.low_mask_bit
#print axioms JsProof.Test262.UriBits.mask_bound
#print axioms JsProof.Test262.UriBits.mask_bit
#print axioms JsProof.Test262.UriBits.masked_bit
#print axioms JsProof.Test262.UriBits.natural
#print axioms JsProof.Test262.UriBits.And32
#print axioms JsProof.Test262.UriBits.masked
#print axioms JsProof.Test262.UriBits.divisible
#print axioms JsProof.Test262.UriBits.low
#print axioms JsProof.Test262.UriBits.from_bits
#print axioms JsProof.Test262.UriBits.unsigned_nat
#print axioms JsProof.Test262.UriBits.signed_nat
#print axioms JsProof.Test262.UriBits.And32.machine
#print axioms JsProof.Test262.UriBits.and_mask
#print axioms JsProof.Test262.UriBits.arithmetic_shift
#print axioms JsProof.Test262.UriBits.positive_sign
#print axioms JsProof.Test262.UriBits.not_nan
#print axioms JsProof.Test262.UriBits.finite
#print axioms JsProof.Test262.UriBits.units
#print axioms JsProof.Test262.UriBits.ratio
#print axioms JsProof.Test262.UriBits.division_rule
#print axioms JsProof.Test262.UriBits.divide
#print axioms JsProof.Test262.UriBits.product_rule
#print axioms JsProof.Test262.UriBits.multiply
#print axioms JsProof.Test262.UriBits.total
#print axioms JsProof.Test262.UriBits.add
#print axioms JsProof.Test262.UriBits.negate_units
#print axioms JsProof.Test262.UriBits.subtract
#print axioms JsProof.Test262.UriBits.extract
#print axioms JsProof.Test262.UriBits.Extract
#print axioms JsProof.Test262.UriBits.extract_eq
#print axioms JsProof.Test262.UriBits.extracted
#print axioms JsProof.Test262.UriBits.low_extract
#print axioms JsProof.Test262.UriBits.top
#print axioms JsProof.Test262.UriBits.payload
#print axioms JsProof.Test262.UriBits.Read.more
#print axioms JsProof.Test262.UriBits.Read.part
#print axioms JsProof.Test262.UriBits.Read.scan
#print axioms JsProof.Test262.UriBits.lex
