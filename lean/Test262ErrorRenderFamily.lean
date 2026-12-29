import Test262ErrorRenderRealm
import Test262ErrorFamilyEval

/-!
The text-only projection allocates exactly the same ordinary error objects, addresses and data slots as the existing ErrorFamily constructor layer, including when no own message was supplied. Kept outside the replay import graph.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ErrorRender
open JsProof.Values JsProof.Objects
open Objects.ErrorText (nameKey messageKey defaultName join)
open Objects.Conversion (toStringKey)
open GlobalVisibility (ascii varKey)

theorem family_object (proto : ObjectId) (m : ErrorFamily.Message) :
    make proto m.value = ErrorFamily.errorObject proto m := by
  cases m <;> rfl

theorem family_build (world : ErrorFamily.World) (m : ErrorFamily.Message) (before : List ObjectId) :
    let h : Store := ⟨world.heap.nodes,before⟩
    let i := (allocate h m.value).1
    let t := (allocate h m.value).2
    let other := world.build 1 m
    other.1 = .object i ∧ t.nodes = other.2.heap.nodes ∧
      ownsData t i = true ∧ (other.2.role i).hasData = true := by
  have fresh := (created ⟨world.heap.nodes,before⟩ m.value).2.2.1
  refine ⟨rfl,?_,fresh,?_⟩
  · unfold allocate ErrorFamily.World.build
    rw [family_object]
    rfl
  · change (ErrorFamily.resolveRole world.heap.nodes.length
      ((world.heap.nodes.length,.instanceData)::world.slots)).hasData = true
    rw [ErrorFamily.resolveRole,ite_eq_left rfl]
    rfl

end JsProof.Test262.ErrorRender
