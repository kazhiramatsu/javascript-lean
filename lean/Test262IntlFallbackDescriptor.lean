import Test262IntlFallbackEnumerate

/-!
verifyProperty on the symbol key. The symbol path uses a direct
enumerability check. Ordinary [[Set]] cannot replace the value and
[[Delete]] cannot remove it. The source instanceof assertion, unlike
Unwrap, reads the inherited intrinsic @@hasInstance method first.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlFallback
open Values Objects


open Intl.Legacy (Family stored)
open IntlLegacy (receiverId receiverValue createdId poison hasKey instanceId)
open IntlConstruction (ctor proto)
open GeneratorMeta (Store)

structure CheckedDescriptor (f : Family) (r : Realm) : Prop where
  consumed : Get poison (observed f r) receiverId r.key receiverValue 1 (.normal inside,observed f r)
  descriptor : (linked r).own r.key = some (stored createdId)
  inherited : Get poison (observed f r) ctor hasKey (.object ctor) 2
    (.normal (.object instanceId),observed f r)
  instanceOf : HasInstance.ResultOf r.ops.ordinary (observed f r) (.object ctor) inside
    (.normal true,observed f r)
  enumerable : (stored createdId).enumerable = false
  immutable : ∀ v, Objects.set poison (observed f r) receiverId r.key v receiverValue 1 =
    some (.normal false,observed f r)
  delete : Deletion.Removed (observed f r) receiverId r.key (.normal false,observed f r)
  unchanged : (observed f r).node receiverId = some (linked r)
  locked : Properties.applyOne .object (observed f r) receiverId r.key
    (.full (stored receiverId)) = some (.typeError,observed f r)

theorem descriptor (f : Family) (r : Realm) : CheckedDescriptor f r := by
  have node : (observed f r).node receiverId = some (linked r) := rfl
  have slot := (chained f r).descriptor
  refine ⟨⟨_,.own node slot,.data⟩,slot,get_iff.mpr ?_,HasInstance.run_iff.mp ?_,
    rfl,?_,.locked node slot rfl,node,?_⟩
  · cases r <;> cases f <;> kernel_rfl
  · cases r <;> cases f <;> kernel_rfl
  · intro v
    have hit : Search (observed f r) receiverId r.key 1 (some ⟨receiverId,stored createdId⟩) :=
      .own node slot
    rw [Objects.set,search_iff.mp hit]
    rfl
  · cases r <;> cases f <;> kernel_rfl

end JsProof.Test262.IntlFallback
