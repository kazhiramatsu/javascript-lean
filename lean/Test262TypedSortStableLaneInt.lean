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

private theorem int8_0_16 : Covers (preserved .int8) 0 16 := ⟨by kernel_rfl⟩
private theorem int8_16_16 : Covers (preserved .int8) 16 16 := ⟨by kernel_rfl⟩
private theorem int8_32_16 : Covers (preserved .int8) 32 16 := ⟨by kernel_rfl⟩
private theorem int8_48_16 : Covers (preserved .int8) 48 16 := ⟨by kernel_rfl⟩
private theorem int8_64_16 : Covers (preserved .int8) 64 16 := ⟨by kernel_rfl⟩
private theorem int8_80_16 : Covers (preserved .int8) 80 16 := ⟨by kernel_rfl⟩
private theorem int8_96_16 : Covers (preserved .int8) 96 16 := ⟨by kernel_rfl⟩
private theorem int8_112_16 : Covers (preserved .int8) 112 16 := ⟨by kernel_rfl⟩
private theorem int8_0_32 : Covers (preserved .int8) 0 32 :=
  combine int8_0_16 int8_16_16
private theorem int8_32_32 : Covers (preserved .int8) 32 32 :=
  combine int8_32_16 int8_48_16
private theorem int8_64_32 : Covers (preserved .int8) 64 32 :=
  combine int8_64_16 int8_80_16
private theorem int8_96_32 : Covers (preserved .int8) 96 32 :=
  combine int8_96_16 int8_112_16
private theorem int8_0_64 : Covers (preserved .int8) 0 64 :=
  combine int8_0_32 int8_32_32
private theorem int8_64_64 : Covers (preserved .int8) 64 64 :=
  combine int8_64_32 int8_96_32
theorem int8_all : Covers (preserved .int8) 0 128 :=
  combine int8_0_64 int8_64_64

private theorem int16_0_16 : Covers (preserved .int16) 0 16 := ⟨by kernel_rfl⟩
private theorem int16_16_16 : Covers (preserved .int16) 16 16 := ⟨by kernel_rfl⟩
private theorem int16_32_16 : Covers (preserved .int16) 32 16 := ⟨by kernel_rfl⟩
private theorem int16_48_16 : Covers (preserved .int16) 48 16 := ⟨by kernel_rfl⟩
private theorem int16_64_16 : Covers (preserved .int16) 64 16 := ⟨by kernel_rfl⟩
private theorem int16_80_16 : Covers (preserved .int16) 80 16 := ⟨by kernel_rfl⟩
private theorem int16_96_16 : Covers (preserved .int16) 96 16 := ⟨by kernel_rfl⟩
private theorem int16_112_16 : Covers (preserved .int16) 112 16 := ⟨by kernel_rfl⟩
private theorem int16_0_32 : Covers (preserved .int16) 0 32 :=
  combine int16_0_16 int16_16_16
private theorem int16_32_32 : Covers (preserved .int16) 32 32 :=
  combine int16_32_16 int16_48_16
private theorem int16_64_32 : Covers (preserved .int16) 64 32 :=
  combine int16_64_16 int16_80_16
private theorem int16_96_32 : Covers (preserved .int16) 96 32 :=
  combine int16_96_16 int16_112_16
private theorem int16_0_64 : Covers (preserved .int16) 0 64 :=
  combine int16_0_32 int16_32_32
private theorem int16_64_64 : Covers (preserved .int16) 64 64 :=
  combine int16_64_32 int16_96_32
theorem int16_all : Covers (preserved .int16) 0 128 :=
  combine int16_0_64 int16_64_64

private theorem int32_0_16 : Covers (preserved .int32) 0 16 := ⟨by kernel_rfl⟩
private theorem int32_16_16 : Covers (preserved .int32) 16 16 := ⟨by kernel_rfl⟩
private theorem int32_32_16 : Covers (preserved .int32) 32 16 := ⟨by kernel_rfl⟩
private theorem int32_48_16 : Covers (preserved .int32) 48 16 := ⟨by kernel_rfl⟩
private theorem int32_64_16 : Covers (preserved .int32) 64 16 := ⟨by kernel_rfl⟩
private theorem int32_80_16 : Covers (preserved .int32) 80 16 := ⟨by kernel_rfl⟩
private theorem int32_96_16 : Covers (preserved .int32) 96 16 := ⟨by kernel_rfl⟩
private theorem int32_112_16 : Covers (preserved .int32) 112 16 := ⟨by kernel_rfl⟩
private theorem int32_0_32 : Covers (preserved .int32) 0 32 :=
  combine int32_0_16 int32_16_16
private theorem int32_32_32 : Covers (preserved .int32) 32 32 :=
  combine int32_32_16 int32_48_16
private theorem int32_64_32 : Covers (preserved .int32) 64 32 :=
  combine int32_64_16 int32_80_16
private theorem int32_96_32 : Covers (preserved .int32) 96 32 :=
  combine int32_96_16 int32_112_16
private theorem int32_0_64 : Covers (preserved .int32) 0 64 :=
  combine int32_0_32 int32_32_32
private theorem int32_64_64 : Covers (preserved .int32) 64 64 :=
  combine int32_64_32 int32_96_32
theorem int32_all : Covers (preserved .int32) 0 128 :=
  combine int32_0_64 int32_64_64
end JsProof.Test262.TypedSortStable
