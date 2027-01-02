import FlowClassPrototypeMarker

/-! Ordinary reachability is equivalent to the positive result of the
    bounded walk. A failure to find the target still need not mean false. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.PrototypeGraph
open Objects
variable {S : Type} {h : Heap S} {i j : ObjectId} {o : Objects.Object}

theorem unmark (node : (marked h j).node i = some o) :
    ∃ v, h.node i = some v ∧ o = markLink j v := by
  rw [marked_node] at node
  cases present : h.node i with
  | none => rw [present] at node; cases node
  | some v =>
    rw [present] at node
    exact ⟨v,rfl,(Option.some.inj node).symm⟩

theorem mark_walk {n} (seek : Seek h i j n) :
    ∃ v, h.node i = some v ∧ Prototypes.walk h j v.prototype n = some true := by
  induction n generalizing i with
  | zero => obtain ⟨_,no⟩ := seek; cases no
  | succ n ih =>
    obtain ⟨_,path⟩ := seek
    cases path with
    | own hit attr =>
      obtain ⟨v,node,rfl⟩ := unmark hit
      rw [mark_own] at attr
      by_cases same : v.prototype = some j
      · exact ⟨v,node,by rw [same,Prototypes.walk,ite_eq_left rfl]⟩
      rw [ite_eq_right same] at attr
      cases attr
    | @parent i obj _ k _ _ hit _ up rest =>
      obtain ⟨v,node,rfl⟩ := unmark hit
      obtain ⟨w,found,done⟩ := ih ⟨_,rest⟩
      refine ⟨v,node,?_⟩
      change v.prototype = some k at up
      rw [up,Prototypes.walk]
      by_cases same : k = j
      · rw [ite_eq_left same]
      rw [ite_eq_right same,found,Option.bind_some]
      exact done

theorem reaches_bounded : Lineage.contains h i j = some true ↔ Reach h i j := by
  refine ⟨fun hit => (Lineage.contains_iff hit).mp rfl,?_⟩
  intro path
  obtain ⟨_,k,more⟩ := marked_path path
  have short : Seek h i j (marked h j).nodes.length := ⟨k,FiniteSearch.replay more⟩
  rw [marked,List.length_map] at short
  obtain ⟨v,node,hit⟩ := mark_walk short
  rw [Lineage.contains,node,Option.bind_some]
  exact hit

end JsProof.Flow.PrototypeGraph
