import FlowClassLinearScope
import ObjectIteratorResult

/-! The Created relation requires a new cell, unchanged prior
    cells and the same extra state. It imposes no bound on the number
    of other fresh cells. Characterize exactly those insertions. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.ResultAllocation
open Objects
variable {S Q R : Type} {h u t : Heap S} {i : ObjectId} {o : Object}

def node (xs : List Object) (i : Nat) : Option Object :=
  (Heap.mk xs ()).node i

theorem preserved_append (xs tail : List Object) {j o}
    (old : node xs j = some o) : node (xs ++ tail) j = some o := by
  induction xs generalizing j with
  | nil => cases j <;> cases old
  | cons x xs ih =>
    cases j with
    | zero => exact old
    | succ j => exact ih old

theorem split_at {ys : List Object} (found : node ys i = some o) :
    ∃ left right, i = left.length ∧ ys = left ++ [o] ++ right := by
  induction ys generalizing i with
  | nil => cases i <;> cases found
  | cons y ys ih =>
    cases i with
    | zero =>
      have same : y = o := Option.some.inj found
      exact ⟨[],ys,rfl,by rw [same];rfl⟩
    | succ i =>
      obtain ⟨front,back,eq,rfl⟩ := ih (i := i) found
      exact ⟨y :: front,back,congrArg Nat.succ eq,rfl⟩

theorem split_extension {xs ys : List Object}
    (fresh : node xs i = none) (found : node ys i = some o)
    (kept : ∀ j v, node xs j = some v → node ys j = some v) :
    ∃ before after, i = (xs ++ before).length ∧ ys = (xs ++ before) ++ [o] ++ after := by
  induction xs generalizing ys i with
  | nil => exact split_at found
  | cons x xs ih =>
    have visible := kept 0 x rfl
    cases ys with
    | nil => cases visible
    | cons y ys =>
      have same : y = x := Option.some.inj visible
      cases same
      cases i with
      | zero => cases fresh
      | succ i =>
        obtain ⟨left,right,eq,rest⟩ := ih (ys := ys) (i := i) fresh found
          (fun j v old => kept (j+1) v old)
        exact ⟨left,right,congrArg Nat.succ eq,congrArg (List.cons x) rest⟩

structure Padding where
  before : List Object := []
  after : List Object := []

def place (p : Padding) (h : Heap S) (o : Object) : ObjectId × Heap S :=
  let first := {h with nodes := h.nodes ++ p.before}
  let (j,w) := first.allocate o
  (j,{w with nodes := w.nodes ++ p.after})

theorem split_heap (fresh : h.node i = none) (found : t.node i = some o)
    (kept : ∀ j v, h.node j = some v → t.node j = some v) (state : t.extra = h.extra) :
    ∃ p, place p h o = (i,t) := by
  obtain ⟨before,after,len,nodes⟩ :=
    split_extension (xs := h.nodes) (ys := t.nodes) fresh found kept
  refine ⟨⟨before,after⟩,?_⟩
  cases t
  dsimp only at state len nodes
  cases state
  rw [len,nodes]
  rfl

end JsProof.Flow.ResultAllocation
