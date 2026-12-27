import ObjectClassDefine

/-!
A static element requests a configurable own property. This conflicts
with the class constructor's non-configurable prototype, while changing
an existing configurable length or name preserves creation order.
-/
set_option backward.match.sparseCases false
namespace JsProof.Objects.ClassDefinition
open Values

open Properties (Fields Applied Applies applyOne applyOne_iff)

variable {S : Type} {h t : Heap S} {id : ObjectId} {k : Key} {o : Object}
  {old : Descriptor} {d : Fields}

theorem conflict (hit : o.own k = some old) (locked : old.configurable = false)
    (requests : d.configurable = some true) : ¬ ∃ updated, Applied o k d updated := by
  rintro ⟨_,next,allowed,_⟩
  unfold Properties.Allowed at allowed
  rw [hit] at allowed
  have flag := (Properties.merge_flags d old).2
  rw [requests] at flag
  rcases allowed.2.1 with change | ⟨⟨fixed,_⟩,_⟩
  · rw [locked] at change;cases change
  · rw [fixed] at flag;cases flag

theorem locked (node : h.node id = some o) (hit : o.own k = some old)
    (protected_ : old.configurable = false) (requests : d.configurable = some true) :
    applyOne .object h id k d = some (.typeError,h) :=
  applyOne_iff.mpr (.reject node (conflict hit protected_ requests))

theorem unlocked (node : h.node id = some o) (hit : o.own k = some old)
    (config : old.configurable = true) (valid : d.valid = true) :
    ∃ u, Applied o k d u ∧ u.creationOrder = o.creationOrder ∧
      applyOne .object h id k d = some (.normal (.object id),h.setNode id u) := by
  let u := Properties.install o k (d.merge old)
  have applied : Applied o k d u := by
    refine ⟨d.merge old,⟨valid,?_⟩,rfl⟩
    rw [hit]
    exact ⟨.inl config,rfl⟩
  refine ⟨u,applied,?_,applyOne_iff.mpr (.write node applied)⟩
  rw [applied.ordered,hit];rfl

theorem replaced (ok : Applies .object h id k d (.normal (.object id),t))
    (node : h.node id = some o) (hit : o.own k = some old) :
    ∃ u, t.node id = some u ∧ u.own k = some (d.merge old) ∧
      u.creationOrder = o.creationOrder := by
  change Applies .object h id k d (Properties.Method.result id true .object,t) at ok
  obtain ⟨before,u,start,applied,after,_⟩ := ok.success
  cases Option.some.inj (node.symm.trans start)
  refine ⟨u,after,?_,by rw [applied.ordered,hit];rfl⟩
  obtain ⟨_,allowed,found⟩ := applied.result
  unfold Properties.Allowed at allowed
  rw [hit] at allowed
  rw [allowed.2.2]
  exact found

end JsProof.Objects.ClassDefinition
