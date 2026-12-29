import ObjectBounds

/-!
Check every prototype edge, including those that a program never reads.
The object graph may share parents. A strict rank decrease rules out all
cycles. The separate node check excludes dangling prototype references.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option Elab.async false
namespace JsProof.Objects.PrototypeRank

variable {S : Type} {h : Heap S} {rank : ObjectId → Nat}

def check (h : Heap S) (rank : ObjectId → Nat) : Nat → List Object → Bool
  | _,[] => true
  | k,x :: xs =>
    let linked := match x.prototype with
      | none => true
      | some j => (h.node j).isSome && decide (rank j < rank k)
    linked && check h rank (k+1) xs

theorem edge {k i : Nat} {x : Object} {xs : List Object}
    (verified : check h rank k xs = true)
    (node : (Heap.mk xs h.extra).node i = some x) :
    h.Valid x.prototype ∧ ∀ j, x.prototype = some j → rank j < rank (k+i) := by
  induction xs generalizing i k with
  | nil => cases i <;> cases node
  | cons y ys ih =>
    rw [check,Bool.and_eq_true] at verified
    cases i with
    | zero =>
      have same : y = x := Option.some.inj node
      subst y
      obtain ⟨hit,_⟩ := verified
      cases parent : x.prototype with
      | none => exact ⟨trivial,fun _ bad => by cases bad⟩
      | some j =>
        rw [parent] at hit
        change ((h.node j).isSome && decide (rank j < rank k)) = true at hit
        rw [Bool.and_eq_true,decide_eq_true_eq] at hit
        refine ⟨?_,?_⟩
        · cases found : h.node j with
          | none => rw [found] at hit; cases hit.1
          | some o => exact ⟨o,found⟩
        · intro l eq; cases eq; exact hit.2
    | succ i =>
      rw [Nat.add_succ,← Nat.succ_add]
      exact ih verified.2 node

theorem whole (verified : check h rank 0 h.nodes = true) : h.Linked ∧ h.Acyclic := by
  refine ⟨fun i _ n => (edge (i := i) verified n).1,Heap.acyclic_of_rank rank ?_⟩
  intro i j _ n e
  have good := (edge (i := i) verified n).2 j e
  rw [Nat.zero_add] at good
  exact good

end JsProof.Objects.PrototypeRank
