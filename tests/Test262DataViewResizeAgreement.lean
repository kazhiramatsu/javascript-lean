import Test262DataViewResize
import Test262TypedArrayResizeBytes

/-! The typed array and DataView projections use the same unshared
resize policy. This check imports both profiles only in the tests. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.DataViewResize.Tests
open Objects Resizable TypedArraySetup TypedArrayStates

private def shape (b : Block) : Extent := ⟨b.size,b.maximum⟩

theorem same_resize (b : Block) (n : Nat) (resources : Bool) :
    let result := Resizable.resize TypedArrayStates.bufferId b n resources
    let other := (shape b).resize n resources
    result.1 = other.1 ∧ shape result.2 = other.2 ∧
    ∀ id i, result.2.data id i =
      TypedArrayResize.reallocate (shape b) other b.data id i := by
  dsimp only [Resizable.resize,shape,Extent.resize]
  cases ok : resources && decide (n ≤ b.maximum)
  · refine ⟨rfl,rfl,fun _ _ => ?_⟩
    rw [TypedArrayResize.reallocate]
    exact (ite_eq_right (fun h => Bool.noConfusion h.1)).symm
  · refine ⟨rfl,rfl,fun id i => ?_⟩
    change copyPrefix TypedArrayStates.bufferId b.size n b.data id i =
      TypedArrayResize.reallocate (shape b) (true,⟨n,b.maximum⟩) b.data id i
    dsimp only [shape,copyPrefix,TypedArrayResize.reallocate]
    by_cases same : id = TypedArrayStates.bufferId
    · rw [ite_eq_left same,ite_eq_left (show true = true ∧ id = TypedArrayStates.bufferId from ⟨rfl,same⟩)]
    · rw [ite_eq_right same,ite_eq_right (fun h => same h.2)]

end JsProof.Test262.DataViewResize.Tests

#print axioms JsProof.Test262.DataViewResize.Tests.same_resize
