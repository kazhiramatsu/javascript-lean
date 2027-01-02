import FlowClassEnumerationTail

/-! Strengthening Created by the exact heap size recovers the executable
    allocation. Conversely, appending even one unrelated object witnesses
    that Created alone is strictly weaker on any successful call. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.Enumeration
open Objects
open Linear (Code machine)
variable {S : Type} {factory : Arrays.Factory S} {vs : List Objects.Value}
variable {h a t : Heap S} {i : ObjectId}

theorem size_change (ok : Enumerate.create factory h vs = some (i,t)) :
    t.nodes.length = h.nodes.length + 1 := by
  rw [Enumerate.create] at ok
  obtain ⟨o,_,made⟩ := Assign.bind_some_iff.mp ok
  cases made
  exact List.length_append

theorem extended_iff {rest} :
    Runs machine (withTail factory vs rest) h i t ↔
      ∃ a, Enumerate.create factory h vs = some (i,a) ∧ t = extended a rest := by
  rw [Linear.runs_iff,withTail,Linear.sequence,create_effect]
  constructor
  · intro ok
    obtain ⟨⟨j,u⟩,made,done⟩ := Assign.bind_some_iff.mp ok
    change some (j,extended u rest) = some (i,t) at done
    cases done
    exact ⟨_,made,rfl⟩
  rintro ⟨a,made,rfl⟩
  rw [made]
  rfl

theorem precise : Enumerate.create factory h vs = some (i,t) ↔
    Enumerate.Created factory h vs i t ∧ t.nodes.length = h.nodes.length + 1 := by
  refine ⟨fun hit => ⟨Enumerate.created hit,size_change hit⟩,?_⟩
  rintro ⟨seen,size⟩
  obtain ⟨rest,ran⟩ := withTail_iff.mpr seen
  obtain ⟨a,hit,rfl⟩ := extended_iff.mp ran
  rw [extended,List.length_append,size_change hit] at size
  have empty : rest.length = 0 := Nat.add_left_cancel size
  cases rest with
  | nil => rw [extended,List.append_nil]; exact hit
  | cons => cases empty

theorem extra_node (ok : Enumerate.create factory h vs = some (i,a)) (o : Object) :
    Enumerate.Created factory h vs i (extended a [o]) ∧
      Enumerate.create factory h vs ≠ some (i,extended a [o]) := by
  refine ⟨withTail_iff.mp ⟨[o],extended_iff.mpr ⟨a,ok,rfl⟩⟩,fun hit => ?_⟩
  have size := size_change hit
  rw [extended,List.length_append,size_change ok] at size
  exact Nat.succ_ne_self _ size

end JsProof.Flow.Enumeration
