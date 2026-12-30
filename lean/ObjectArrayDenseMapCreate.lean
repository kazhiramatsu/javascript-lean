import ObjectArrayDenseTrace
import ObjectArrayDescriptor

/-!
Array.prototype.map for intrinsic Array species, dense sources and pure callbacks.
The destination starts with no indexed properties. Each output is installed with
CreateDataPropertyOrThrow, and the proof preserves every other heap node.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.ArrayCallback.DenseMap
open Assign (indexKey)
open Arrays (maxLength)
variable {S : Type} {h t : Heap S} {r k n : Nat} {p : Option ObjectId}

def create (h : Heap S) (r k : Nat) (v : Value) : Option (Outcome S Unit) := do
  let o ← h.node r
  let (n,w) ← Arrays.lengthOf o
  let u ← Arrays.element o n w (indexKey k) (.full (.fresh v))
  return (.normal (),h.setNode r u)

def field (h : Heap S) (r k : Nat) := (h.node r).bind fun o => o.own (indexKey k)

def Fresh (h : Heap S) (p : Option ObjectId) (r n k : Nat) :=
  ∃ o, h.node r = some o ∧ o.prototype = p ∧ o.extensible = true ∧
    Arrays.lengthOf o = some (n,true) ∧
    ∀ j, k ≤ j → j < n → o.own (indexKey j) = none

theorem initial (h : Heap S) (p : Option ObjectId) (small : n ≤ maxLength) :
    Fresh (h.allocate (Arrays.build p n [])).2 p h.nodes.length n 0 := by
  refine ⟨_,h.node_allocate _,rfl,rfl,Arrays.build_length _ _ small,?_⟩
  intro j _ lt
  rw [Arrays.build_slot _ _ (xs:=[]) (by decide) (Nat.lt_of_lt_of_le lt small)]
  rfl

def Frame (h t : Heap S) (r : Nat) :=
  t.extra = h.extra ∧ ∀ i, i ≠ r → t.node i = h.node i

theorem extend (fresh : Fresh h p r n k) (small : n ≤ maxLength) (inside : k < n) (v : Value) :
    ∃ t, create h r k v = some (.normal (),t) ∧ Fresh t p r n (k+1) ∧
      Frame h t r ∧ field t r k = some (.fresh v) ∧
      ∀ j, j < k → field t r j = field h r j := by
  obtain ⟨o,node,proto,open',size,holes⟩ := fresh
  have bound := Nat.lt_of_lt_of_le inside small
  let u := o.put (indexKey k) (.fresh v)
  have below : Arrays.eligible n (indexKey k) = false := by
    apply Bool.eq_false_iff.mpr
    intro past
    obtain ⟨j,key,ge⟩ := Arrays.eligible_iff.mp past
    cases Option.some.inj ((Arrays.indexKey_parses bound).symm.trans key)
    exact Nat.not_le_of_lt inside ge
  have entry : Arrays.element o n true (indexKey k) (.full (.fresh v)) = some u := by
    apply Arrays.element_iff.mpr
    refine ⟨.fresh v,Properties.validate_iff.mp ?_,.inl ⟨below,rfl⟩⟩
    rw [open',holes k (Nat.le_refl _) inside]
    rfl
  let t := h.setNode r u
  have next : t.node r = some u := Heap.node_setNode node _
  refine ⟨t,?_,⟨u,next,proto,open',?_,?_⟩,⟨rfl,fun _ ne => h.node_setNode_other ne _⟩,?_,?_⟩
  · rw [create,node]
    dsimp only [Bind.bind,Option.bind]
    rw [size]
    dsimp only [Option.bind]
    rw [entry]
    rfl
  · rw [Arrays.lengthOf,Object.own_put_other _ (Ne.symm (Arrays.indexKey_not_length bound))]
    exact size
  · intro j past lt
    have diff : indexKey j ≠ indexKey k := fun eq =>
      Nat.ne_of_gt past (Arrays.indexKey_injective (Nat.lt_of_lt_of_le lt small) bound eq)
    rw [Object.own_put_other _ diff]
    exact holes j (Nat.le_trans (Nat.le_succ _) past) lt
  · rw [field,next]
    exact Object.own_put _ _ _
  · intro j lt
    have diff : indexKey j ≠ indexKey k := fun eq =>
      Nat.ne_of_lt lt (Arrays.indexKey_injective (Nat.lt_trans lt bound) bound eq)
    rw [field,next,field,node]
    exact Object.own_put_other _ diff _

end JsProof.Objects.ArrayCallback.DenseMap
