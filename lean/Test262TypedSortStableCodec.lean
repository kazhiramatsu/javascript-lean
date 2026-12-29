import Test262TypedSortStableLaneInt
import Test262TypedSortStableLaneUint
import Test262TypedSortStableLaneFloat
import Test262TypedIndexMid
import Test262TypedIndexHigh
import Test262TypedIndices

/-!
All ten Number element types and all 128 canonical index strings.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSortStable
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element)
open TypedArrayFamily (Family)
open TypedColumn (Normalized)
open TypedIndices (bounded certified)
open TypedIndices.Scalar (block4 block5 block6 block7)

theorem lossless {e : Element} (seen : Family.numeric.contains e = true) :
    Covers (preserved e) 0 128 := by
  cases e with
  | float64 => exact float64_all
  | float32 => exact float32_all
  | float16 => exact float16_all
  | int32 => exact int32_all
  | int16 => exact int16_all
  | int8 => exact int8_all
  | uint32 => exact uint32_all
  | uint16 => exact uint16_all
  | uint8 => exact uint8_all
  | clamped => exact clamped_all
  | bigInt64 | bigUint64 => cases seen

def Below (xs : List Nat) := ∀ n ∈ xs, n < 128

theorem normalized {e : Element} {xs : List Nat} (seen : Family.numeric.contains e = true)
    (small : Below xs) : Normalized e (xs.map cell) (xs.map cell) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    exact .cons (exact (lossless seen) (small _ (.head _))) (ih (fun n h => small _ (.tail _ h)))

theorem named {i} (lt : i < 128) : TypedSearch.KeyProof i := by
  by_cases low : i < 64
  · exact bounded low
  by_cases a : i < 80
  · exact TypedIndices.key (certified block4 (Nat.le_of_not_lt low) a)
  by_cases b : i < 96
  · exact TypedIndices.key (certified block5 (Nat.le_of_not_lt a) b)
  by_cases c : i < 112
  · exact TypedIndices.key (certified block6 (Nat.le_of_not_lt b) c)
  exact TypedIndices.key (certified block7 (Nat.le_of_not_lt c) lt)
end JsProof.Test262.TypedSortStable
