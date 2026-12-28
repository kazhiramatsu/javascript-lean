import ObjectRegExpGroupPairs
import ObjectRegExpIndices

/-! Frame and ordering facts for MakeMatchIndicesIndexPairArray.
Reserve both identities before allocating pairs. No existing
node can be lost to a subsequent pair allocation. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpGroupPositions
open RegExpUnit (groupsKey)
open RegExpNames (Names)
open RegExpIndices (key)
open RegExpTracks (Hit)

variable {S : Type} {x y z : Pending S} {h t : Heap S}

theorem item_frame (made : RegExpIndices.Item proto s h r v t) (old : h.node i = some o) :
    t.node i = some o := by
  cases made with
  | absent => exact old
  | @pair r j u valid alloc =>
    have ok := Heap.allocate_preserves old (RegExpIndices.pair proto r)
    rw [alloc] at ok
    exact ok

theorem Filled.frame (ok : Filled proto s state ns i x z) (old : x.heap.node j = some o) :
    z.heap.node j = some o := by
  induction ok with
  | nil => exact old
  | cons entry _ ih => exact ih (item_frame entry.pair old)

theorem Filled.field (ok : Filled proto s state ns i x z)
    (small : i + ns.length ≤ Arrays.maxLength) (notIndex : Key.arrayIndex k = none) :
    z.array.own k = x.array.own k := by
  induction ok with
  | nil => rfl
  | @cons b i name v t ns u entry _ ih =>
    have bound : i + 1 + ns.length ≤ Arrays.maxLength := by
      rw [Nat.add_right_comm];exact small
    have lt : i < Arrays.maxLength := Nat.le_trans (Nat.le_add_right _ _) bound
    rw [ih bound,entry.data,Object.own_put_other _ (Ne.symm (RegExpCore.disjoint lt notIndex))]

def initial (proto n : Nat) (h : Heap S) : Pending S :=
  let a := (Arrays.build (some proto) n []).put groupsKey (.fresh (.object (h.nodes.length+1)))
  ⟨((h.allocate a).2.allocate {}).2,a,{}⟩

theorem reserved (proto n : Nat) (h : Heap S) :
    let b := initial proto n h
    b.heap.node h.nodes.length = some b.array ∧
    b.heap.node (h.nodes.length+1) = some b.groups ∧
    b.array.own groupsKey = some (.fresh (.object (h.nodes.length+1))) ∧
    h.node h.nodes.length = none ∧ (h.allocate b.array).2.node (h.nodes.length+1) = none := by
  let a := (initial proto n h).array
  have id := RegExpNames.next_id h a {}
  refine ⟨Heap.allocate_preserves (h.node_allocate a) {},?_,Object.own_put ..,h.allocate_fresh a,?_⟩
  · rw [← id];exact Heap.node_allocate ..
  · rw [← id];exact Heap.allocate_fresh ..

structure Populated (proto : ObjectId) (s : Values.Text) (ns : Names) (a : Hit)
    (h : Heap S) (y : Pending S) : Prop where
  small : ns.length + 1 < Arrays.maxLength
  whole : ∃ v x, Added proto s (initial proto (ns.length+1) h) 0 none (some a.whole) v x ∧
    Filled proto s a.stop ns 1 x y

theorem Populated.shape (done : Populated proto s ns a h z) :
    z.groups.prototype = none ∧ z.groups.creationOrder = order ns [] ∧
    z.groups.ownKeys = (RegExpNames.groups (a.view s).stop ns).ownKeys ∧
    z.array.own groupsKey = some (.fresh (.object (h.nodes.length+1))) := by
  obtain ⟨v,x,entry,filled⟩ := done.whole
  have ord : z.groups.creationOrder = order ns [] := by
    rw [filled.layout.1,entry.field];rfl
  have bound : 1 + ns.length ≤ Arrays.maxLength := by
    rw [Nat.add_comm];exact Nat.le_of_lt done.small
  refine ⟨?_,ord,?_,?_⟩
  · rw [filled.layout.2,entry.field];rfl
  · unfold Object.ownKeys
    rw [text_order,ord]
  · rw [filled.field bound (k := groupsKey) rfl,entry.data,Object.own_put_other _ (by decide)]
    exact (reserved ..).2.2.1

theorem Populated.frame (done : Populated proto s ns a h z)
    (old : (initial proto (ns.length+1) h).heap.node i = some o) : z.heap.node i = some o := by
  obtain ⟨_,_,entry,filled⟩ := done.whole
  exact filled.frame (item_frame entry.pair old)

end JsProof.Objects.RegExpGroupPositions
