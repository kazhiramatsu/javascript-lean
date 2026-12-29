import ObjectTypedSorted
import Test262Reflexivity

/-!
Totality and stability over arbitrary lists with IEEE special values.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.TypedArrays.Order
open Values

#print axioms JsProof.Objects.TypedArrays.Order.below_nan
#print axioms JsProof.Objects.TypedArrays.Order.increasing
#print axioms JsProof.Objects.TypedArrays.Order.zeros
#print axioms JsProof.Objects.TypedArrays.Order.ordered
#print axioms JsProof.Objects.TypedArrays.Order.tied_rank
#print axioms JsProof.Objects.TypedArrays.Order.compare
#print axioms JsProof.Objects.TypedArrays.Order.ordinal_lt
#print axioms JsProof.Objects.TypedArrays.Order.ordinal_eq
#print axioms JsProof.Objects.TypedArrays.Order.number_order
#print axioms JsProof.Objects.TypedArrays.Order.bigint_order
#print axioms JsProof.Objects.TypedArrays.Order.order_iff
#print axioms JsProof.Objects.TypedArrays.Order.InOrder.unique
#print axioms JsProof.Objects.TypedArrays.Order.InOrder.length
#print axioms JsProof.Objects.TypedArrays.Order.InOrder.stable
#print axioms JsProof.Objects.TypedArrays.Order.mapped
#print axioms JsProof.Objects.TypedArrays.Order.total
#print axioms JsProof.Objects.TypedArrays.Order.numbers
#print axioms JsProof.Objects.TypedArrays.Order.bigints

set_option exponentiation.threshold 4096
theorem signed_nan : order (key false) [ .number .posZero, .number .nan, .number .negZero,
    .number .posInfinity, .number .negInfinity, .number .nan ] =
    some [.number .negInfinity,.number .negZero,.number .posZero,
      .number .posInfinity,.number .nan,.number .nan] := by kernel_rfl

theorem big : order (key true) [.big 100,.big 8,.big (-9),.big 8] =
    some [.big (-9),.big 8,.big 8,.big 100] := by kernel_rfl

theorem mixed_rejected : order (key true) [.big 100,.number .posZero] = none := by kernel_rfl

theorem no_lexicographic :
    ¬ InOrder (key false) [.number (.ofNat 20),.number (.ofNat 3)]
      [.number (.ofNat 20),.number (.ofNat 3)] := by
  intro valid
  have h : order (key false) [.number (.ofNat 20),.number (.ofNat 3)] =
      some [.number (.ofNat 3),.number (.ofNat 20)] := by kernel_rfl
  rw [order_iff.mpr valid] at h
  have eq : Number.ofNat 20 = Number.ofNat 3 := by
    exact Datum.number.inj (List.cons.inj (Option.some.inj h)).1
  exact (show Number.ofNat 20 ≠ Number.ofNat 3 from by decide) eq

#print axioms JsProof.Objects.TypedArrays.Order.signed_nan
#print axioms JsProof.Objects.TypedArrays.Order.big
#print axioms JsProof.Objects.TypedArrays.Order.mixed_rejected
#print axioms JsProof.Objects.TypedArrays.Order.no_lexicographic

end JsProof.Objects.TypedArrays.Order
