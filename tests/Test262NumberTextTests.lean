import Test262NumberText
import Test262Reflexivity

/-! Kernel checks on signed zeros, boundary exponents, rounding carries,
subnormals and values on either side of the safe-integer boundary. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.NumberText.Tests
open Values

theorem write_posZero :
    render (Number.ofBits 0x0000000000000000) =
      some [48] := by kernel_rfl

theorem write_negZero :
    render (Number.ofBits 0x8000000000000000) =
      some [48] := by kernel_rfl

theorem write_notNumber :
    render (Number.ofBits 0x7ff8000000000000) =
      some [78,97,78] := by kernel_rfl

theorem write_posInf :
    render (Number.ofBits 0x7ff0000000000000) =
      some [73,110,102,105,110,105,116,121] := by kernel_rfl

theorem write_negInf :
    render (Number.ofBits 0xfff0000000000000) =
      some [45,73,110,102,105,110,105,116,121] := by kernel_rfl

theorem write_smallest :
    render (Number.ofBits 0x0000000000000001) =
      some [53,101,45,51,50,52] := by kernel_rfl

theorem write_negativeTiny :
    render (Number.ofBits 0x8000000000000001) =
      some [45,53,101,45,51,50,52] := by kernel_rfl

theorem write_oneE20 :
    render (Number.ofBits 0x4415af1d78b58c40) =
      some [49,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48] := by kernel_rfl

theorem write_oneE21 :
    render (Number.ofBits 0x444b1ae4d6e2ef50) =
      some [49,101,43,50,49] := by kernel_rfl

theorem write_oneE22 :
    render (Number.ofBits 0x4480f0cf064dd592) =
      some [49,101,43,50,50] := by kernel_rfl

theorem write_oneEm5 :
    render (Number.ofBits 0x3ee4f8b588e368f1) =
      some [48,46,48,48,48,48,49] := by kernel_rfl

theorem write_oneEm6 :
    render (Number.ofBits 0x3eb0c6f7a0b5ed8d) =
      some [48,46,48,48,48,48,48,49] := by kernel_rfl

theorem write_oneEm7 :
    render (Number.ofBits 0x3e7ad7f29abcaf48) =
      some [49,101,45,55] := by kernel_rfl

theorem write_oneEm8 :
    render (Number.ofBits 0x3e45798ee2308c3a) =
      some [49,101,45,56] := by kernel_rfl

theorem write_oneE23 :
    render (Number.ofBits 0x44b52d02c7e14af6) =
      some [49,101,43,50,51] := by kernel_rfl

theorem write_hard :
    render (Number.ofBits 0x43abc16d674ec801) =
      some [49,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,49,48,48] := by kernel_rfl

theorem write_frac :
    render (Number.ofBits 0x405edd2f1a9fbe77) =
      some [49,50,51,46,52,53,54] := by kernel_rfl

theorem write_fractionMore :
    render (Number.ofBits 0x405ec7e6b6ee3e37) =
      some [49,50,51,46,49,50,51,52,53,54,55] := by kernel_rfl

theorem write_minus :
    render (Number.ofBits 0xbf826e978d4fdf3b) =
      some [45,48,46,48,48,57] := by kernel_rfl

theorem write_subnormal :
    render (Number.ofBits 0x000fffffffffffff) =
      some [50,46,50,50,53,48,55,51,56,53,56,53,48,55,50,48,49,101,45,51,48,56] := by kernel_rfl

theorem write_normal :
    render (Number.ofBits 0x0010000000000000) =
      some [50,46,50,50,53,48,55,51,56,53,56,53,48,55,50,48,49,52,101,45,51,48,56] := by kernel_rfl

theorem write_fractionSum :
    render (Number.ofBits 0x3fd3333333333334) =
      some [48,46,51,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,52] := by kernel_rfl

theorem write_pi :
    render (Number.ofBits 0x400921fb54442d18) =
      some [51,46,49,52,49,53,57,50,54,53,51,53,56,57,55,57,51] := by kernel_rfl

theorem write_max :
    render (Number.ofBits 0x7fefffffffffffff) =
      some [49,46,55,57,55,54,57,51,49,51,52,56,54,50,51,49,53,55,101,43,51,48,56] := by kernel_rfl

theorem write_low :
    render (Number.ofBits 0x3ff0000000000001) =
      some [49,46,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,50] := by kernel_rfl

theorem write_tieEven :
    render (Number.ofBits 0x4340000000000000) =
      some [57,48,48,55,49,57,57,50,53,52,55,52,48,57,57,50] := by kernel_rfl

theorem write_afterTie :
    render (Number.ofBits 0x4340000000000002) =
      some [57,48,48,55,49,57,57,50,53,52,55,52,48,57,57,54] := by kernel_rfl

theorem write_negativeLarge :
    render (Number.ofBits 0xc5596f90d7171d8b) =
      some [45,49,46,50,51,101,43,50,54] := by kernel_rfl

#print axioms JsProof.Test262.NumberText.Tests.write_posZero
#print axioms JsProof.Test262.NumberText.Tests.write_negZero
#print axioms JsProof.Test262.NumberText.Tests.write_notNumber
#print axioms JsProof.Test262.NumberText.Tests.write_posInf
#print axioms JsProof.Test262.NumberText.Tests.write_negInf
#print axioms JsProof.Test262.NumberText.Tests.write_smallest
#print axioms JsProof.Test262.NumberText.Tests.write_negativeTiny
#print axioms JsProof.Test262.NumberText.Tests.write_oneE20
#print axioms JsProof.Test262.NumberText.Tests.write_oneE21
#print axioms JsProof.Test262.NumberText.Tests.write_oneE22
#print axioms JsProof.Test262.NumberText.Tests.write_oneEm5
#print axioms JsProof.Test262.NumberText.Tests.write_oneEm6
#print axioms JsProof.Test262.NumberText.Tests.write_oneEm7
#print axioms JsProof.Test262.NumberText.Tests.write_oneEm8
#print axioms JsProof.Test262.NumberText.Tests.write_oneE23
#print axioms JsProof.Test262.NumberText.Tests.write_hard
#print axioms JsProof.Test262.NumberText.Tests.write_frac
#print axioms JsProof.Test262.NumberText.Tests.write_fractionMore
#print axioms JsProof.Test262.NumberText.Tests.write_minus
#print axioms JsProof.Test262.NumberText.Tests.write_subnormal
#print axioms JsProof.Test262.NumberText.Tests.write_normal
#print axioms JsProof.Test262.NumberText.Tests.write_fractionSum
#print axioms JsProof.Test262.NumberText.Tests.write_pi
#print axioms JsProof.Test262.NumberText.Tests.write_max
#print axioms JsProof.Test262.NumberText.Tests.write_low
#print axioms JsProof.Test262.NumberText.Tests.write_tieEven
#print axioms JsProof.Test262.NumberText.Tests.write_afterTie
#print axioms JsProof.Test262.NumberText.Tests.write_negativeLarge

end JsProof.Test262.NumberText.Tests
