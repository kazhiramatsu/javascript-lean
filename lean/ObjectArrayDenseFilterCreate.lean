import ObjectArrayDenseMap

/-!
ECMA-262 §23.1.3.8 and §10.4.2.1. Filter's target starts at
length zero, unlike map. Each accepted value appends at the previous
length via array [[DefineOwnProperty]], preserving all earlier cells.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.ArrayCallback.DenseFilter
open Assign (indexKey)
open Arrays (maxLength)
open DenseMap (create field Frame)
variable {S : Type} {h : Heap S} {r n : Nat} {p : Option ObjectId}

structure Growing (h : Heap S) (p : Option ObjectId) (r n : Nat) : Prop where
  bound : n ≤ maxLength
  state : ∃ o, h.node r = some o ∧ o.prototype = p ∧ o.extensible = true ∧
    Arrays.lengthOf o = some (n,true) ∧
    ∀ j, n ≤ j → j < maxLength → o.own (indexKey j) = none

theorem initial (h : Heap S) (p : Option ObjectId) :
    Growing (h.allocate (Arrays.build p 0 [])).2 p h.nodes.length 0 := by
  refine ⟨Nat.zero_le _,_,h.node_allocate _,rfl,rfl,Arrays.build_length _ _ (Nat.zero_le _),?_⟩
  intro j _ ok
  rw [Arrays.build_slot _ _ (xs:=[]) (Nat.zero_le _) ok]
  rfl

theorem append (ready : Growing h p r n) (inside : n < maxLength) (v : Value) :
    ∃ t, create h r n v = some (.normal (),t) ∧ Growing t p r (n+1) ∧ Frame h t r ∧
      field t r n = some (.fresh v) ∧ ∀ j, j < n → field t r j = field h r j := by
  obtain ⟨o,node,proto,unlocked,size,holes⟩ := ready.state
  let u := Arrays.withLength (o.put (indexKey n) (.fresh v)) (n+1) true
  have idx := Arrays.indexKey_parses inside
  have make : Arrays.defineSlot o n true (indexKey n) (.fresh v) = some u :=
    Arrays.define_slot_iff.mpr (.inr ⟨n,idx,Nat.le_refl _,rfl,rfl⟩)
  have entry : Arrays.element o n true (indexKey n) (.full (.fresh v)) = some u := by
    rw [Arrays.element,unlocked,holes n (Nat.le_refl _) inside]
    exact make
  let t := h.setNode r u
  have next : t.node r = some u := Heap.node_setNode node _
  have length := Arrays.defined_length make idx size
  rw [Nat.max_eq_right (Nat.le_succ _)] at length
  refine ⟨t,?_,⟨inside,u,next,proto,unlocked,length,?_⟩,
    ⟨rfl,fun _ ne => h.node_setNode_other ne _⟩,?_,?_⟩
  · rw [create,node]
    dsimp only [Bind.bind,Option.bind]
    rw [size]
    dsimp only [Option.bind]
    rw [entry];rfl
  · intro j past ok
    have diff : indexKey j ≠ indexKey n := fun eq =>
      Nat.ne_of_gt past (Arrays.indexKey_injective ok inside eq)
    rw [Arrays.defined_frame make diff (Arrays.indexKey_not_length ok)]
    exact holes j (Nat.le_trans (Nat.le_succ _) past) ok
  · rw [field,next]
    exact Arrays.defined_slot make
  · intro j lt
    have bound := Nat.lt_trans lt inside
    have diff : indexKey j ≠ indexKey n := fun eq =>
      Nat.ne_of_lt lt (Arrays.indexKey_injective bound inside eq)
    rw [field,next,field,node]
    exact Arrays.defined_frame make diff (Arrays.indexKey_not_length bound)

end JsProof.Objects.ArrayCallback.DenseFilter
