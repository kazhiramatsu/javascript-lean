import Test262TypedSortStableLanes
import Test262TypedIndexFacts

/-!
Extend the established 0 through 127 scalar tables to 255 for both Int32 storage and canonical numeric property keys. Separate kernel equalities keep individual memory consumption bounded.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedSorted
open Objects TypedSortStable

set_option maxHeartbeats 1200000

def check (i : Nat) := TypedIndices.Scalar.checkedKey i && preserved .int32 i

private theorem block128_8 : Covers check 128 8 := ⟨by kernel_rfl⟩
private theorem block136_8 : Covers check 136 8 := ⟨by kernel_rfl⟩
private theorem block144_8 : Covers check 144 8 := ⟨by kernel_rfl⟩
private theorem block152_8 : Covers check 152 8 := ⟨by kernel_rfl⟩
private theorem block160_8 : Covers check 160 8 := ⟨by kernel_rfl⟩
private theorem block168_8 : Covers check 168 8 := ⟨by kernel_rfl⟩
private theorem block176_8 : Covers check 176 8 := ⟨by kernel_rfl⟩
private theorem block184_8 : Covers check 184 8 := ⟨by kernel_rfl⟩
private theorem block192_8 : Covers check 192 8 := ⟨by kernel_rfl⟩
private theorem block200_8 : Covers check 200 8 := ⟨by kernel_rfl⟩
private theorem block208_8 : Covers check 208 8 := ⟨by kernel_rfl⟩
private theorem block216_8 : Covers check 216 8 := ⟨by kernel_rfl⟩
private theorem block224_8 : Covers check 224 8 := ⟨by kernel_rfl⟩
private theorem block232_8 : Covers check 232 8 := ⟨by kernel_rfl⟩
private theorem block240_8 : Covers check 240 8 := ⟨by kernel_rfl⟩
private theorem block248_8 : Covers check 248 8 := ⟨by kernel_rfl⟩

private theorem block128_16 : Covers check 128 16 := combine block128_8 block136_8
private theorem block144_16 : Covers check 144 16 := combine block144_8 block152_8
private theorem block160_16 : Covers check 160 16 := combine block160_8 block168_8
private theorem block176_16 : Covers check 176 16 := combine block176_8 block184_8
private theorem block192_16 : Covers check 192 16 := combine block192_8 block200_8
private theorem block208_16 : Covers check 208 16 := combine block208_8 block216_8
private theorem block224_16 : Covers check 224 16 := combine block224_8 block232_8
private theorem block240_16 : Covers check 240 16 := combine block240_8 block248_8

private theorem block128_32 : Covers check 128 32 := combine block128_16 block144_16
private theorem block160_32 : Covers check 160 32 := combine block160_16 block176_16
private theorem block192_32 : Covers check 192 32 := combine block192_16 block208_16
private theorem block224_32 : Covers check 224 32 := combine block224_16 block240_16

private theorem block128_64 : Covers check 128 64 := combine block128_32 block160_32
private theorem block192_64 : Covers check 192 64 := combine block192_32 block224_32

theorem block128_128 : Covers check 128 128 := combine block128_64 block192_64

end JsProof.Test262.SmTypedSorted
