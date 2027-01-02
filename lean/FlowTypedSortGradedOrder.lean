import FlowTypedSortGradedQueries
import FlowTypedChangeGather

/-! Agreement includes comparator results for the pairs an engine
might never request. A successful arrangement determines its whole
output, including the order of distinct elements with equal grades. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.GradedSort
open Linear (Code machine effect)
open Objects.TypedArrays.Order (Allowed Query Access)
open Objects.TypedArrays.NatSort (Grade Agrees Scheduled Queries datum key)
variable {compare : Compare} {cmp : Spec} {g : Grade} {big : Bool}
  {xs ys : List Nat} {qs : List Query} {answers : List Bool}

open Objects.TypedArrays.NatSort (Sorted sign scalar)
open Test262.TypedChangeComposition (Ordered ordered_iff)

def Stable (big : Bool) (g : Grade) (xs ys : List Nat) (compare : Compare) :=
  (∀ x ∈ xs, ∀ y ∈ xs, Runs machine (compare (scalar big x) (scalar big y))
      () (sign (g x) (g y)) ()) ∧
  Schedule g compare big xs ∧
  Ordered (key g) (xs.map (datum big)) (ys.map (datum big)) ∧
  ys.Perm xs

theorem stable_iff (ok : Models compare cmp) :
    Stable big g xs ys compare ↔ Sorted big g xs ys cmp := by
  rw [Stable,schedule_iff ok,ordered_iff]
  constructor
  · rintro ⟨pairs,all,sorted,same⟩
    exact ⟨fun _ x _ y => (ok ..).mp (pairs _ x _ y),all,sorted,same,
      fun _ ran => Objects.TypedArrays.Order.InOrder.unique ran sorted⟩
  · intro old
    exact ⟨fun _ x _ y => (ok ..).mpr (old.every _ x _ y),old.trace,old.stable,old.same⟩

end JsProof.Flow.GradedSort
