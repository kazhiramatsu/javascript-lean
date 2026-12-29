import ObjectOwnDescriptorsRules
import ObjectDefineOwn

/-! Reconfiguration is order-preserving. A fresh descriptor map also
has the original [[OwnPropertyKeys]] order, including ordered indices,
creation-ordered non-index names and the separate symbol suffix. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.OwnDescriptors
variable {S : Type} {bag : Descriptor → Object} {src r b : Object} {ks : List Key}
  {h t : Heap S} {proto i : ObjectId}

theorem existing {k d f} (own : src.own k = some d)
    (defined : Properties.Applied src k f b) : b.ownKeys = src.ownKeys := by
  unfold Object.ownKeys
  rw [defined.ordered,own]
  rfl

theorem Steps.insertion (ok : Steps bag src ks h r b t) (unique : ks.Nodup)
    (keys : ∀ k ∈ ks, (src.own k).isSome = true)
    (new : ∀ k ∈ ks, r.own k = none) :
    b.creationOrder = r.creationOrder ++ ks := by
  induction ok with
  | done => exact (List.append_nil _).symm
  | @skip k ks _ _ _ _ missing _ _ =>
    have present := keys k (.head _)
    rw [missing] at present
    cases present
  | @next k _ _ _ _ _ _ _ _ _ _ _ ih =>
    obtain ⟨absent,distinct⟩ := List.nodup_cons.mp unique
    have fresh := new k (.head _)
    rw [ih distinct (fun a mem => keys a (.tail _ mem)),Object.creationOrder_put,fresh]
    · exact List.append_assoc _ [k] _
    · intro a mem
      have ne : a ≠ k := by intro eq; cases eq; exact absent mem
      rw [Object.own_put_other _ ne]
      exact new a (.tail _ mem)

theorem Built.order (built : Built proto bag h src i t) (unique : src.Unique) :
    ∃ o, t.node i = some o ∧ o.creationOrder = src.ownKeys ∧ o.ownKeys = src.ownKeys := by
  obtain ⟨u,b,s,alloc,steps,rfl⟩ := built
  cases alloc
  have created : b.creationOrder = src.ownKeys :=
    steps.insertion (src.ownKeys_unique unique) (fun k => (src.mem_ownKeys k).mp)
      (fun _ _ => rfl)
  refine ⟨b,Heap.node_setNode (steps.frame (h.node_allocate _)) b,created,?_⟩
  have sorted : b.creationOrder.Pairwise (fun x y => x.rank ≤ y.rank) := by
    rw [created]; exact src.ownKeys_sorted
  exact (b.ownKeys_of_ordered sorted).trans created

end JsProof.Objects.OwnDescriptors
