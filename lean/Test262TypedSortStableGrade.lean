import Test262TypedSortStableWindow
import Test262CompoundNumbers

/-!
Compute both halves of the comparator with Number::divide and
Number::bitwiseOR. The resulting Number is an exact nonnegative
integer on this entire input range. No formula based on the original
integer is assumed in the expression evaluator.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSortStable
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096

open Test262.Compound.ArithmeticNumber (run)
def bucket (n : Nat) := n / 4

def term (x : Number) : Option Number := do
  let q ← run x (.ofNat 4) .div
  run q (.ofNat 0) .bor

def matchesBucket (i : Nat) :=
  decide (term (.ofNat i) = some (.ofNat (bucket i)))

private theorem grade_0_4 : Covers matchesBucket 0 4 := ⟨by kernel_rfl⟩
private theorem grade_4_4 : Covers matchesBucket 4 4 := ⟨by kernel_rfl⟩
private theorem grade_8_4 : Covers matchesBucket 8 4 := ⟨by kernel_rfl⟩
private theorem grade_12_4 : Covers matchesBucket 12 4 := ⟨by kernel_rfl⟩
private theorem grade_16_4 : Covers matchesBucket 16 4 := ⟨by kernel_rfl⟩
private theorem grade_20_4 : Covers matchesBucket 20 4 := ⟨by kernel_rfl⟩
private theorem grade_24_4 : Covers matchesBucket 24 4 := ⟨by kernel_rfl⟩
private theorem grade_28_4 : Covers matchesBucket 28 4 := ⟨by kernel_rfl⟩
private theorem grade_32_4 : Covers matchesBucket 32 4 := ⟨by kernel_rfl⟩
private theorem grade_36_4 : Covers matchesBucket 36 4 := ⟨by kernel_rfl⟩
private theorem grade_40_4 : Covers matchesBucket 40 4 := ⟨by kernel_rfl⟩
private theorem grade_44_4 : Covers matchesBucket 44 4 := ⟨by kernel_rfl⟩
private theorem grade_48_4 : Covers matchesBucket 48 4 := ⟨by kernel_rfl⟩
private theorem grade_52_4 : Covers matchesBucket 52 4 := ⟨by kernel_rfl⟩
private theorem grade_56_4 : Covers matchesBucket 56 4 := ⟨by kernel_rfl⟩
private theorem grade_60_4 : Covers matchesBucket 60 4 := ⟨by kernel_rfl⟩
private theorem grade_64_4 : Covers matchesBucket 64 4 := ⟨by kernel_rfl⟩
private theorem grade_68_4 : Covers matchesBucket 68 4 := ⟨by kernel_rfl⟩
private theorem grade_72_4 : Covers matchesBucket 72 4 := ⟨by kernel_rfl⟩
private theorem grade_76_4 : Covers matchesBucket 76 4 := ⟨by kernel_rfl⟩
private theorem grade_80_4 : Covers matchesBucket 80 4 := ⟨by kernel_rfl⟩
private theorem grade_84_4 : Covers matchesBucket 84 4 := ⟨by kernel_rfl⟩
private theorem grade_88_4 : Covers matchesBucket 88 4 := ⟨by kernel_rfl⟩
private theorem grade_92_4 : Covers matchesBucket 92 4 := ⟨by kernel_rfl⟩
private theorem grade_96_4 : Covers matchesBucket 96 4 := ⟨by kernel_rfl⟩
private theorem grade_100_4 : Covers matchesBucket 100 4 := ⟨by kernel_rfl⟩
private theorem grade_104_4 : Covers matchesBucket 104 4 := ⟨by kernel_rfl⟩
private theorem grade_108_4 : Covers matchesBucket 108 4 := ⟨by kernel_rfl⟩
private theorem grade_112_4 : Covers matchesBucket 112 4 := ⟨by kernel_rfl⟩
private theorem grade_116_4 : Covers matchesBucket 116 4 := ⟨by kernel_rfl⟩
private theorem grade_120_4 : Covers matchesBucket 120 4 := ⟨by kernel_rfl⟩
private theorem grade_124_4 : Covers matchesBucket 124 4 := ⟨by kernel_rfl⟩
private theorem grade_0_8 : Covers matchesBucket 0 8 :=
  combine grade_0_4 grade_4_4
private theorem grade_8_8 : Covers matchesBucket 8 8 :=
  combine grade_8_4 grade_12_4
private theorem grade_16_8 : Covers matchesBucket 16 8 :=
  combine grade_16_4 grade_20_4
private theorem grade_24_8 : Covers matchesBucket 24 8 :=
  combine grade_24_4 grade_28_4
private theorem grade_32_8 : Covers matchesBucket 32 8 :=
  combine grade_32_4 grade_36_4
private theorem grade_40_8 : Covers matchesBucket 40 8 :=
  combine grade_40_4 grade_44_4
private theorem grade_48_8 : Covers matchesBucket 48 8 :=
  combine grade_48_4 grade_52_4
private theorem grade_56_8 : Covers matchesBucket 56 8 :=
  combine grade_56_4 grade_60_4
private theorem grade_64_8 : Covers matchesBucket 64 8 :=
  combine grade_64_4 grade_68_4
private theorem grade_72_8 : Covers matchesBucket 72 8 :=
  combine grade_72_4 grade_76_4
private theorem grade_80_8 : Covers matchesBucket 80 8 :=
  combine grade_80_4 grade_84_4
private theorem grade_88_8 : Covers matchesBucket 88 8 :=
  combine grade_88_4 grade_92_4
private theorem grade_96_8 : Covers matchesBucket 96 8 :=
  combine grade_96_4 grade_100_4
private theorem grade_104_8 : Covers matchesBucket 104 8 :=
  combine grade_104_4 grade_108_4
private theorem grade_112_8 : Covers matchesBucket 112 8 :=
  combine grade_112_4 grade_116_4
private theorem grade_120_8 : Covers matchesBucket 120 8 :=
  combine grade_120_4 grade_124_4
private theorem grade_0_16 : Covers matchesBucket 0 16 :=
  combine grade_0_8 grade_8_8
private theorem grade_16_16 : Covers matchesBucket 16 16 :=
  combine grade_16_8 grade_24_8
private theorem grade_32_16 : Covers matchesBucket 32 16 :=
  combine grade_32_8 grade_40_8
private theorem grade_48_16 : Covers matchesBucket 48 16 :=
  combine grade_48_8 grade_56_8
private theorem grade_64_16 : Covers matchesBucket 64 16 :=
  combine grade_64_8 grade_72_8
private theorem grade_80_16 : Covers matchesBucket 80 16 :=
  combine grade_80_8 grade_88_8
private theorem grade_96_16 : Covers matchesBucket 96 16 :=
  combine grade_96_8 grade_104_8
private theorem grade_112_16 : Covers matchesBucket 112 16 :=
  combine grade_112_8 grade_120_8
private theorem grade_0_32 : Covers matchesBucket 0 32 :=
  combine grade_0_16 grade_16_16
private theorem grade_32_32 : Covers matchesBucket 32 32 :=
  combine grade_32_16 grade_48_16
private theorem grade_64_32 : Covers matchesBucket 64 32 :=
  combine grade_64_16 grade_80_16
private theorem grade_96_32 : Covers matchesBucket 96 32 :=
  combine grade_96_16 grade_112_16
private theorem grade_0_64 : Covers matchesBucket 0 64 :=
  combine grade_0_32 grade_32_32
private theorem grade_64_64 : Covers matchesBucket 64 64 :=
  combine grade_64_32 grade_96_32
theorem grade_all : Covers matchesBucket 0 128 :=
  combine grade_0_64 grade_64_64

theorem bucket_at {i} (lt : i < 128) :
    term (.ofNat i) = some (.ofNat (bucket i)) :=
  of_decide_eq_true (by_window grade_all i lt)
end JsProof.Test262.TypedSortStable
