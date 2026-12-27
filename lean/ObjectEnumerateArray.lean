import ObjectAssignBox
import ObjectArrayLiteral

/-!
CreateArrayFromList for lists whose length fits an Array. The fresh
identity, length and indexed data descriptors are fixed before the next
observable operation. Entry pairs are allocated one at a time.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Enumerate
open Values

variable {S : Type}

def create (factory : Arrays.Factory S) (h : Heap S) (vs : List Value) :
    Option (ObjectId × Heap S) := do
  let obj ← Arrays.literal factory.prototype (vs.map some)
  let (i,t) := h.allocate obj
  return (i,{t with extra := factory.brand i t.extra})

structure Created (f : Arrays.Factory S) (h : Heap S) (vs : List Value)
    (i : ObjectId) (t : Heap S) : Prop where
  id : i = h.nodes.length
  fresh : h.node i = none
  shape : ∃ o, t.node i = some o ∧ Arrays.literal f.prototype (vs.map some) = some o
  preserves : ∀ {j o}, h.node j = some o → t.node j = some o
  brand : t.extra = f.brand i h.extra

variable {f : Arrays.Factory S} {h t : Heap S} {i : ObjectId} {vs : List Value}

theorem created (ok : create f h vs = some (i,t)) : Created f h vs i t := by
  rw [create] at ok
  obtain ⟨o,built,ok⟩ := Assign.bind_some_iff.mp ok
  cases ok
  exact ⟨rfl,h.allocate_fresh o,⟨o,h.node_allocate o,built⟩,
    fun hit => Heap.allocate_preserves hit o,rfl⟩

theorem create_small (f : Arrays.Factory S) (h : Heap S)
    (small : vs.length ≤ Arrays.maxLength) : ∃ i t, create f h vs = some (i,t) := by
  rw [create,Arrays.literal,List.length_map,ite_eq_left small]
  exact ⟨_,_,rfl⟩

theorem Created.length (made : Created f h vs i t) :
    ∃ o, t.node i = some o ∧ o.prototype = f.prototype ∧
      Arrays.lengthOf o = some (vs.length,true) ∧ o.extensible = true := by
  obtain ⟨o,node,built⟩ := made.shape
  have len := Arrays.literal_length built
  rw [List.length_map] at len
  refine ⟨o,node,len.2,len.1,?_⟩
  rw [Arrays.literal] at built
  split at built
  · cases built; rfl
  · cases built

def element : List Value → Nat → Option Value
  | [],_ => none
  | v::_,0 => some v
  | _::vs,n+1 => element vs n

theorem dense_at (vs : List Value) (i : Nat) :
    Arrays.slot (vs.map some) i = element vs i := by
  induction vs generalizing i with
  | nil => rfl
  | cons v vs ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i

theorem Created.index (made : Created f h vs i t) (n : Nat) (small : n < Arrays.maxLength) :
    ∃ o, t.node i = some o ∧ o.own (Assign.indexKey n) = (element vs n).map Descriptor.fresh := by
  obtain ⟨o,node,built⟩ := made.shape
  refine ⟨o,node,?_⟩
  rw [Arrays.literal_slot built n small,dense_at]
end JsProof.Objects.Enumerate
