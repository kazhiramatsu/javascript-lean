import Test262NumericTextRules
import Test262Reflexivity

/-! Binary64 encodings for conversion boundaries. Node.js reads these same
UTF-16 sequences as an independent regression check. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
namespace JsProof.Test262.NumericText.Tests
open Values

private def bits (s : Text) : Option Binary64 := (toNumber s).map Number.bits

theorem read_empty : bits [] = some 0x0000000000000000 := by kernel_rfl

theorem read_ascii : bits [9,10,11,12,13,32] = some 0x0000000000000000 := by kernel_rfl

theorem read_whitespace : bits [160,5760,8192,8193,8194,8195,8196,8197,8198,8199,8200,8201,8202,8232,8233,8239,8287,12288,65279] = some 0x0000000000000000 := by kernel_rfl

theorem read_padded : bits [160,32,43,48,48,49,50,46,53,48,48,101,45,49,8233] = some 0x3ff4000000000000 := by kernel_rfl

theorem read_zero : bits [48] = some 0x0000000000000000 := by kernel_rfl

theorem read_negZero : bits [45,48] = some 0x8000000000000000 := by kernel_rfl

theorem read_negTiny : bits [45,49,101,45,52,48,57,54] = some 0x8000000000000000 := by kernel_rfl

theorem read_tiny : bits [53,101,45,51,50,52] = some 0x0000000000000001 := by kernel_rfl

theorem read_tinyBelow : bits [50,101,45,51,50,52] = some 0x0000000000000000 := by kernel_rfl

theorem read_max : bits [49,46,55,57,55,54,57,51,49,51,52,56,54,50,51,49,53,55,101,51,48,56] = some 0x7fefffffffffffff := by kernel_rfl

theorem read_over : bits [45,49,46,55,57,55,54,57,51,49,51,52,56,54,50,51,49,53,57,101,51,48,56] = some 0xfff0000000000000 := by kernel_rfl

theorem read_near : bits [50,46,50,50,53,48,55,51,56,53,56,53,48,55,50,48,49,52,101,45,51,48,56] = some 0x0010000000000000 := by kernel_rfl

theorem read_posInf : bits [73,110,102,105,110,105,116,121] = some 0x7ff0000000000000 := by kernel_rfl

theorem read_plusInf : bits [43,73,110,102,105,110,105,116,121] = some 0x7ff0000000000000 := by kernel_rfl

theorem read_negInf : bits [10,45,73,110,102,105,110,105,116,121,32] = some 0xfff0000000000000 := by kernel_rfl

theorem read_decimal : bits [49,50,46,51,52,53] = some 0x4028b0a3d70a3d71 := by kernel_rfl

theorem read_ends : bits [50,46] = some 0x4000000000000000 := by kernel_rfl

theorem read_pointExp : bits [45,46,50,53,69,43,50] = some 0xc039000000000000 := by kernel_rfl

theorem read_noFrac : bits [49,53,46,69,45,49] = some 0x3ff8000000000000 := by kernel_rfl

theorem read_integerExp : bits [49,48,101,50] = some 0x408f400000000000 := by kernel_rfl

theorem read_odd : bits [57,48,48,55,49,57,57,50,53,52,55,52,48,57,57,51] = some 0x4340000000000000 := by kernel_rfl

theorem read_up : bits [57,48,48,55,49,57,57,50,53,52,55,52,48,57,57,53] = some 0x4340000000000002 := by kernel_rfl

theorem read_bigintText : bits [49,50,51,110] = some 0x7ff8000000000000 := by kernel_rfl

theorem read_power : bits [49,101,52,48,57,54] = some 0x7ff0000000000000 := by kernel_rfl

theorem read_leading : bits [48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,52,50] = some 0x4045000000000000 := by kernel_rfl

theorem read_trailing : bits [52,50,120] = some 0x7ff8000000000000 := by kernel_rfl

theorem read_binary : bits [48,98,49,48,49] = some 0x4014000000000000 := by kernel_rfl

theorem read_binaryCap : bits [48,66,49,48] = some 0x4000000000000000 := by kernel_rfl

theorem read_oct : bits [48,111,54,52,52] = some 0x407a400000000000 := by kernel_rfl

theorem read_octCap : bits [48,79,55,53] = some 0x404e800000000000 := by kernel_rfl

theorem read_hex : bits [48,120,70,70,102,101] = some 0x40efffc000000000 := by kernel_rfl

theorem read_hexCap : bits [48,88,97,98,99] = some 0x40a5780000000000 := by kernel_rfl

theorem read_hexRounded : bits [48,120,50,48,48,48,48,48,48,48,48,48,48,48,48,49] = some 0x4340000000000000 := by kernel_rfl

theorem read_hexOdd : bits [48,120,50,48,48,48,48,48,48,48,48,48,48,48,48,51] = some 0x4340000000000002 := by kernel_rfl

theorem read_decOct : bits [48,55,55] = some 0x4053400000000000 := by kernel_rfl

theorem read_separators : bits [49,95,48] = some 0x7ff8000000000000 := by kernel_rfl

theorem read_sign : bits [45] = some 0x7ff8000000000000 := by kernel_rfl

theorem read_noNumber : bits [43,43,49] = some 0x7ff8000000000000 := by kernel_rfl

theorem read_point : bits [46] = some 0x7ff8000000000000 := by kernel_rfl

theorem read_exponent : bits [45,49,101,43] = some 0x7ff8000000000000 := by kernel_rfl

theorem read_signHex : bits [43,48,120,102,102] = some 0x7ff8000000000000 := by kernel_rfl

theorem read_negBin : bits [45,48,98,49] = some 0x7ff8000000000000 := by kernel_rfl

theorem read_negOct : bits [45,48,111,49] = some 0x7ff8000000000000 := by kernel_rfl

theorem read_badBinary : bits [48,98,50] = some 0x7ff8000000000000 := by kernel_rfl

theorem read_badOctal : bits [48,111,57] = some 0x7ff8000000000000 := by kernel_rfl

theorem read_badHex : bits [48,120,103] = some 0x7ff8000000000000 := by kernel_rfl

theorem read_emptyHex : bits [48,120] = some 0x7ff8000000000000 := by kernel_rfl

theorem read_splitNumber : bits [49,32,50] = some 0x7ff8000000000000 := by kernel_rfl

theorem read_trailNul : bits [53,0] = some 0x7ff8000000000000 := by kernel_rfl

theorem read_wide : bits [65299] = some 0x7ff8000000000000 := by kernel_rfl

theorem read_nextLine : bits [133] = some 0x7ff8000000000000 := by kernel_rfl

theorem read_zeroWidth : bits [8203] = some 0x7ff8000000000000 := by kernel_rfl

theorem read_vowel : bits [6158] = some 0x7ff8000000000000 := by kernel_rfl

theorem read_nan : bits [78,97,78] = some 0x7ff8000000000000 := by kernel_rfl

theorem read_dotExp : bits [46,101,48] = some 0x7ff8000000000000 := by kernel_rfl

theorem read_word : bits [105,110,102,105,110,105,116,121] = some 0x7ff8000000000000 := by kernel_rfl

theorem read_unicodeMinus : bits [8722,57] = some 0x7ff8000000000000 := by kernel_rfl

theorem read_fractionZero : bits [45,48,48,48,46,48,48,48,101,43,49,50] = some 0x8000000000000000 := by kernel_rfl

theorem read_hexSpace : bits [8232,48,120,67,48,70,70,69,69,8233] = some 0x41681ffdc0000000 := by kernel_rfl

theorem read_firstLarge : bits [49,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48] = some 0x4415af1d78b58c40 := by kernel_rfl

theorem read_preciseLarge : bits [49,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,50,48,48,48,48] = some 0x4415af1d78b58c41 := by kernel_rfl

theorem read_lastPlain : bits [57,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57,48,48,48,48,48] = some 0x444b1ae4d6e2ef4f := by kernel_rfl

theorem read_scaled : bits [48,46,48,49,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,101,43,50,51] = some 0x444b1ae4d6e2ef50 := by kernel_rfl

theorem read_surrogate : bits [57343] = some 0x7ff8000000000000 := by kernel_rfl

theorem tooManyDigits : toNumber [49,50,51,52,53,54,55,56,57,48,49,50,51,52,53,54,55,56,57,48,49] = none := by kernel_rfl

theorem largeExp : toNumber [49,101,52,48,57,55] = none := by kernel_rfl

theorem smallExp : toNumber [48,46,49,101,45,52,48,57,54] = none := by kernel_rfl

#print axioms JsProof.Test262.NumericText.scan_complete
#print axioms JsProof.Test262.NumericText.Scans.result
#print axioms JsProof.Test262.NumericText.scan_iff
#print axioms JsProof.Test262.NumericText.Scans.length
#print axioms JsProof.Test262.NumericText.Scans.stopped
#print axioms JsProof.Test262.NumericText.Scans.unique
#print axioms JsProof.Test262.NumericText.reduce_exact
#print axioms JsProof.Test262.NumericText.evaluate_iff
#print axioms JsProof.Test262.NumericText.toNumber_iff
#print axioms JsProof.Test262.NumericText.Converts.unique
#print axioms JsProof.Test262.NumericText.invalid_iff
#print axioms JsProof.Test262.NumericText.empty
#print axioms JsProof.Test262.NumericText.too_large
#print axioms JsProof.Test262.NumericText.decimal_domain
#print axioms JsProof.Test262.NumericText.decimal_zero

#print axioms JsProof.Test262.NumericText.Tests.read_empty
#print axioms JsProof.Test262.NumericText.Tests.read_ascii
#print axioms JsProof.Test262.NumericText.Tests.read_whitespace
#print axioms JsProof.Test262.NumericText.Tests.read_padded
#print axioms JsProof.Test262.NumericText.Tests.read_zero
#print axioms JsProof.Test262.NumericText.Tests.read_negZero
#print axioms JsProof.Test262.NumericText.Tests.read_negTiny
#print axioms JsProof.Test262.NumericText.Tests.read_tiny
#print axioms JsProof.Test262.NumericText.Tests.read_tinyBelow
#print axioms JsProof.Test262.NumericText.Tests.read_max
#print axioms JsProof.Test262.NumericText.Tests.read_over
#print axioms JsProof.Test262.NumericText.Tests.read_near
#print axioms JsProof.Test262.NumericText.Tests.read_posInf
#print axioms JsProof.Test262.NumericText.Tests.read_plusInf
#print axioms JsProof.Test262.NumericText.Tests.read_negInf
#print axioms JsProof.Test262.NumericText.Tests.read_decimal
#print axioms JsProof.Test262.NumericText.Tests.read_ends
#print axioms JsProof.Test262.NumericText.Tests.read_pointExp
#print axioms JsProof.Test262.NumericText.Tests.read_noFrac
#print axioms JsProof.Test262.NumericText.Tests.read_integerExp
#print axioms JsProof.Test262.NumericText.Tests.read_odd
#print axioms JsProof.Test262.NumericText.Tests.read_up
#print axioms JsProof.Test262.NumericText.Tests.read_bigintText
#print axioms JsProof.Test262.NumericText.Tests.read_power
#print axioms JsProof.Test262.NumericText.Tests.read_leading
#print axioms JsProof.Test262.NumericText.Tests.read_trailing
#print axioms JsProof.Test262.NumericText.Tests.read_binary
#print axioms JsProof.Test262.NumericText.Tests.read_binaryCap
#print axioms JsProof.Test262.NumericText.Tests.read_oct
#print axioms JsProof.Test262.NumericText.Tests.read_octCap
#print axioms JsProof.Test262.NumericText.Tests.read_hex
#print axioms JsProof.Test262.NumericText.Tests.read_hexCap
#print axioms JsProof.Test262.NumericText.Tests.read_hexRounded
#print axioms JsProof.Test262.NumericText.Tests.read_hexOdd
#print axioms JsProof.Test262.NumericText.Tests.read_decOct
#print axioms JsProof.Test262.NumericText.Tests.read_separators
#print axioms JsProof.Test262.NumericText.Tests.read_sign
#print axioms JsProof.Test262.NumericText.Tests.read_noNumber
#print axioms JsProof.Test262.NumericText.Tests.read_point
#print axioms JsProof.Test262.NumericText.Tests.read_exponent
#print axioms JsProof.Test262.NumericText.Tests.read_signHex
#print axioms JsProof.Test262.NumericText.Tests.read_negBin
#print axioms JsProof.Test262.NumericText.Tests.read_negOct
#print axioms JsProof.Test262.NumericText.Tests.read_badBinary
#print axioms JsProof.Test262.NumericText.Tests.read_badOctal
#print axioms JsProof.Test262.NumericText.Tests.read_badHex
#print axioms JsProof.Test262.NumericText.Tests.read_emptyHex
#print axioms JsProof.Test262.NumericText.Tests.read_splitNumber
#print axioms JsProof.Test262.NumericText.Tests.read_trailNul
#print axioms JsProof.Test262.NumericText.Tests.read_wide
#print axioms JsProof.Test262.NumericText.Tests.read_nextLine
#print axioms JsProof.Test262.NumericText.Tests.read_zeroWidth
#print axioms JsProof.Test262.NumericText.Tests.read_vowel
#print axioms JsProof.Test262.NumericText.Tests.read_nan
#print axioms JsProof.Test262.NumericText.Tests.read_dotExp
#print axioms JsProof.Test262.NumericText.Tests.read_word
#print axioms JsProof.Test262.NumericText.Tests.read_unicodeMinus
#print axioms JsProof.Test262.NumericText.Tests.read_fractionZero
#print axioms JsProof.Test262.NumericText.Tests.read_hexSpace
#print axioms JsProof.Test262.NumericText.Tests.read_firstLarge
#print axioms JsProof.Test262.NumericText.Tests.read_preciseLarge
#print axioms JsProof.Test262.NumericText.Tests.read_lastPlain
#print axioms JsProof.Test262.NumericText.Tests.read_scaled
#print axioms JsProof.Test262.NumericText.Tests.read_surrogate
#print axioms JsProof.Test262.NumericText.Tests.tooManyDigits
#print axioms JsProof.Test262.NumericText.Tests.largeExp
#print axioms JsProof.Test262.NumericText.Tests.smallExp

end JsProof.Test262.NumericText.Tests
