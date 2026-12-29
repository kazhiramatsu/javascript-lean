import Test262TypedSortStableLanes

/-!
Block certificates for primitive typed-array storage. The separate
proof boundaries keep the kernel from materializing a 128-element heap.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSortStable
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 4096

private theorem float16_0_16 : Covers (preserved .float16) 0 16 := ⟨by kernel_rfl⟩
private theorem float16_16_16 : Covers (preserved .float16) 16 16 := ⟨by kernel_rfl⟩
private theorem float16_32_16 : Covers (preserved .float16) 32 16 := ⟨by kernel_rfl⟩
private theorem float16_48_16 : Covers (preserved .float16) 48 16 := ⟨by kernel_rfl⟩
private theorem float16_64_16 : Covers (preserved .float16) 64 16 := ⟨by kernel_rfl⟩
private theorem float16_80_16 : Covers (preserved .float16) 80 16 := ⟨by kernel_rfl⟩
private theorem float16_96_16 : Covers (preserved .float16) 96 16 := ⟨by kernel_rfl⟩
private theorem float16_112_16 : Covers (preserved .float16) 112 16 := ⟨by kernel_rfl⟩
private theorem float16_0_32 : Covers (preserved .float16) 0 32 :=
  combine float16_0_16 float16_16_16
private theorem float16_32_32 : Covers (preserved .float16) 32 32 :=
  combine float16_32_16 float16_48_16
private theorem float16_64_32 : Covers (preserved .float16) 64 32 :=
  combine float16_64_16 float16_80_16
private theorem float16_96_32 : Covers (preserved .float16) 96 32 :=
  combine float16_96_16 float16_112_16
private theorem float16_0_64 : Covers (preserved .float16) 0 64 :=
  combine float16_0_32 float16_32_32
private theorem float16_64_64 : Covers (preserved .float16) 64 64 :=
  combine float16_64_32 float16_96_32
theorem float16_all : Covers (preserved .float16) 0 128 :=
  combine float16_0_64 float16_64_64

private theorem float32_0_16 : Covers (preserved .float32) 0 16 := ⟨by kernel_rfl⟩
private theorem float32_16_16 : Covers (preserved .float32) 16 16 := ⟨by kernel_rfl⟩
private theorem float32_32_16 : Covers (preserved .float32) 32 16 := ⟨by kernel_rfl⟩
private theorem float32_48_16 : Covers (preserved .float32) 48 16 := ⟨by kernel_rfl⟩
private theorem float32_64_16 : Covers (preserved .float32) 64 16 := ⟨by kernel_rfl⟩
private theorem float32_80_16 : Covers (preserved .float32) 80 16 := ⟨by kernel_rfl⟩
private theorem float32_96_16 : Covers (preserved .float32) 96 16 := ⟨by kernel_rfl⟩
private theorem float32_112_16 : Covers (preserved .float32) 112 16 := ⟨by kernel_rfl⟩
private theorem float32_0_32 : Covers (preserved .float32) 0 32 :=
  combine float32_0_16 float32_16_16
private theorem float32_32_32 : Covers (preserved .float32) 32 32 :=
  combine float32_32_16 float32_48_16
private theorem float32_64_32 : Covers (preserved .float32) 64 32 :=
  combine float32_64_16 float32_80_16
private theorem float32_96_32 : Covers (preserved .float32) 96 32 :=
  combine float32_96_16 float32_112_16
private theorem float32_0_64 : Covers (preserved .float32) 0 64 :=
  combine float32_0_32 float32_32_32
private theorem float32_64_64 : Covers (preserved .float32) 64 64 :=
  combine float32_64_32 float32_96_32
theorem float32_all : Covers (preserved .float32) 0 128 :=
  combine float32_0_64 float32_64_64

private theorem float64_0_16 : Covers (preserved .float64) 0 16 := ⟨by kernel_rfl⟩
private theorem float64_16_16 : Covers (preserved .float64) 16 16 := ⟨by kernel_rfl⟩
private theorem float64_32_16 : Covers (preserved .float64) 32 16 := ⟨by kernel_rfl⟩
private theorem float64_48_16 : Covers (preserved .float64) 48 16 := ⟨by kernel_rfl⟩
private theorem float64_64_16 : Covers (preserved .float64) 64 16 := ⟨by kernel_rfl⟩
private theorem float64_80_16 : Covers (preserved .float64) 80 16 := ⟨by kernel_rfl⟩
private theorem float64_96_16 : Covers (preserved .float64) 96 16 := ⟨by kernel_rfl⟩
private theorem float64_112_16 : Covers (preserved .float64) 112 16 := ⟨by kernel_rfl⟩
private theorem float64_0_32 : Covers (preserved .float64) 0 32 :=
  combine float64_0_16 float64_16_16
private theorem float64_32_32 : Covers (preserved .float64) 32 32 :=
  combine float64_32_16 float64_48_16
private theorem float64_64_32 : Covers (preserved .float64) 64 32 :=
  combine float64_64_16 float64_80_16
private theorem float64_96_32 : Covers (preserved .float64) 96 32 :=
  combine float64_96_16 float64_112_16
private theorem float64_0_64 : Covers (preserved .float64) 0 64 :=
  combine float64_0_32 float64_32_32
private theorem float64_64_64 : Covers (preserved .float64) 64 64 :=
  combine float64_64_32 float64_96_32
theorem float64_all : Covers (preserved .float64) 0 128 :=
  combine float64_0_64 float64_64_64
end JsProof.Test262.TypedSortStable
