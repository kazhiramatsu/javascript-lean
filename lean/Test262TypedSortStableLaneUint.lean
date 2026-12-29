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

private theorem uint8_0_16 : Covers (preserved .uint8) 0 16 := ⟨by kernel_rfl⟩
private theorem uint8_16_16 : Covers (preserved .uint8) 16 16 := ⟨by kernel_rfl⟩
private theorem uint8_32_16 : Covers (preserved .uint8) 32 16 := ⟨by kernel_rfl⟩
private theorem uint8_48_16 : Covers (preserved .uint8) 48 16 := ⟨by kernel_rfl⟩
private theorem uint8_64_16 : Covers (preserved .uint8) 64 16 := ⟨by kernel_rfl⟩
private theorem uint8_80_16 : Covers (preserved .uint8) 80 16 := ⟨by kernel_rfl⟩
private theorem uint8_96_16 : Covers (preserved .uint8) 96 16 := ⟨by kernel_rfl⟩
private theorem uint8_112_16 : Covers (preserved .uint8) 112 16 := ⟨by kernel_rfl⟩
private theorem uint8_0_32 : Covers (preserved .uint8) 0 32 :=
  combine uint8_0_16 uint8_16_16
private theorem uint8_32_32 : Covers (preserved .uint8) 32 32 :=
  combine uint8_32_16 uint8_48_16
private theorem uint8_64_32 : Covers (preserved .uint8) 64 32 :=
  combine uint8_64_16 uint8_80_16
private theorem uint8_96_32 : Covers (preserved .uint8) 96 32 :=
  combine uint8_96_16 uint8_112_16
private theorem uint8_0_64 : Covers (preserved .uint8) 0 64 :=
  combine uint8_0_32 uint8_32_32
private theorem uint8_64_64 : Covers (preserved .uint8) 64 64 :=
  combine uint8_64_32 uint8_96_32
theorem uint8_all : Covers (preserved .uint8) 0 128 :=
  combine uint8_0_64 uint8_64_64

private theorem uint16_0_16 : Covers (preserved .uint16) 0 16 := ⟨by kernel_rfl⟩
private theorem uint16_16_16 : Covers (preserved .uint16) 16 16 := ⟨by kernel_rfl⟩
private theorem uint16_32_16 : Covers (preserved .uint16) 32 16 := ⟨by kernel_rfl⟩
private theorem uint16_48_16 : Covers (preserved .uint16) 48 16 := ⟨by kernel_rfl⟩
private theorem uint16_64_16 : Covers (preserved .uint16) 64 16 := ⟨by kernel_rfl⟩
private theorem uint16_80_16 : Covers (preserved .uint16) 80 16 := ⟨by kernel_rfl⟩
private theorem uint16_96_16 : Covers (preserved .uint16) 96 16 := ⟨by kernel_rfl⟩
private theorem uint16_112_16 : Covers (preserved .uint16) 112 16 := ⟨by kernel_rfl⟩
private theorem uint16_0_32 : Covers (preserved .uint16) 0 32 :=
  combine uint16_0_16 uint16_16_16
private theorem uint16_32_32 : Covers (preserved .uint16) 32 32 :=
  combine uint16_32_16 uint16_48_16
private theorem uint16_64_32 : Covers (preserved .uint16) 64 32 :=
  combine uint16_64_16 uint16_80_16
private theorem uint16_96_32 : Covers (preserved .uint16) 96 32 :=
  combine uint16_96_16 uint16_112_16
private theorem uint16_0_64 : Covers (preserved .uint16) 0 64 :=
  combine uint16_0_32 uint16_32_32
private theorem uint16_64_64 : Covers (preserved .uint16) 64 64 :=
  combine uint16_64_32 uint16_96_32
theorem uint16_all : Covers (preserved .uint16) 0 128 :=
  combine uint16_0_64 uint16_64_64

private theorem uint32_0_16 : Covers (preserved .uint32) 0 16 := ⟨by kernel_rfl⟩
private theorem uint32_16_16 : Covers (preserved .uint32) 16 16 := ⟨by kernel_rfl⟩
private theorem uint32_32_16 : Covers (preserved .uint32) 32 16 := ⟨by kernel_rfl⟩
private theorem uint32_48_16 : Covers (preserved .uint32) 48 16 := ⟨by kernel_rfl⟩
private theorem uint32_64_16 : Covers (preserved .uint32) 64 16 := ⟨by kernel_rfl⟩
private theorem uint32_80_16 : Covers (preserved .uint32) 80 16 := ⟨by kernel_rfl⟩
private theorem uint32_96_16 : Covers (preserved .uint32) 96 16 := ⟨by kernel_rfl⟩
private theorem uint32_112_16 : Covers (preserved .uint32) 112 16 := ⟨by kernel_rfl⟩
private theorem uint32_0_32 : Covers (preserved .uint32) 0 32 :=
  combine uint32_0_16 uint32_16_16
private theorem uint32_32_32 : Covers (preserved .uint32) 32 32 :=
  combine uint32_32_16 uint32_48_16
private theorem uint32_64_32 : Covers (preserved .uint32) 64 32 :=
  combine uint32_64_16 uint32_80_16
private theorem uint32_96_32 : Covers (preserved .uint32) 96 32 :=
  combine uint32_96_16 uint32_112_16
private theorem uint32_0_64 : Covers (preserved .uint32) 0 64 :=
  combine uint32_0_32 uint32_32_32
private theorem uint32_64_64 : Covers (preserved .uint32) 64 64 :=
  combine uint32_64_32 uint32_96_32
theorem uint32_all : Covers (preserved .uint32) 0 128 :=
  combine uint32_0_64 uint32_64_64

private theorem clamped_0_16 : Covers (preserved .clamped) 0 16 := ⟨by kernel_rfl⟩
private theorem clamped_16_16 : Covers (preserved .clamped) 16 16 := ⟨by kernel_rfl⟩
private theorem clamped_32_16 : Covers (preserved .clamped) 32 16 := ⟨by kernel_rfl⟩
private theorem clamped_48_16 : Covers (preserved .clamped) 48 16 := ⟨by kernel_rfl⟩
private theorem clamped_64_16 : Covers (preserved .clamped) 64 16 := ⟨by kernel_rfl⟩
private theorem clamped_80_16 : Covers (preserved .clamped) 80 16 := ⟨by kernel_rfl⟩
private theorem clamped_96_16 : Covers (preserved .clamped) 96 16 := ⟨by kernel_rfl⟩
private theorem clamped_112_16 : Covers (preserved .clamped) 112 16 := ⟨by kernel_rfl⟩
private theorem clamped_0_32 : Covers (preserved .clamped) 0 32 :=
  combine clamped_0_16 clamped_16_16
private theorem clamped_32_32 : Covers (preserved .clamped) 32 32 :=
  combine clamped_32_16 clamped_48_16
private theorem clamped_64_32 : Covers (preserved .clamped) 64 32 :=
  combine clamped_64_16 clamped_80_16
private theorem clamped_96_32 : Covers (preserved .clamped) 96 32 :=
  combine clamped_96_16 clamped_112_16
private theorem clamped_0_64 : Covers (preserved .clamped) 0 64 :=
  combine clamped_0_32 clamped_32_32
private theorem clamped_64_64 : Covers (preserved .clamped) 64 64 :=
  combine clamped_64_32 clamped_96_32
theorem clamped_all : Covers (preserved .clamped) 0 128 :=
  combine clamped_0_64 clamped_64_64
end JsProof.Test262.TypedSortStable
