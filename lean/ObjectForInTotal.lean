import ObjectForInCapacity

/-!
Each node costs at most one parent transition plus its number
of string keys. The final null cursor costs one step. No accessor or
other code can be invoked by the enumeration itself.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Objects.ForIn
open JsProof.Values (Text)
variable {S : Type} {h : Heap S} {i : ObjectId} {o : Object} {c n : Cursor} {fuel : Nat}

def Ends (h : Heap S) (c : Cursor) (fuel : Nat) :=
  ∃ ks, run still fuel h c = some (ks,h)

theorem Ends.skip (s : Step h c (.skip n)) (more : Ends h n fuel) :
    Ends h c (fuel+1) := by
  obtain ⟨ks,eq⟩ := more
  refine ⟨ks,?_⟩
  rw [run,s.run]
  exact eq

theorem Ends.emit {k : Text} (s : Step h c (.emit k n)) (more : Ends h n fuel) :
    Ends h c (fuel+1) := by
  obtain ⟨ks,eq⟩ := more
  refine ⟨k::ks,?_⟩
  rw [run,s.run]
  dsimp only [Bind.bind,Option.bind,still]
  rw [eq]
  rfl

theorem stop (empty : c.base = none) (enough : 1 ≤ fuel) : Ends h c fuel := by
  cases fuel with
  | zero => exact False.elim (Nat.not_succ_le_zero _ enough)
  | succ n =>
    refine ⟨[],?_⟩
    rw [run,(Step.stop (h := h) empty).run]
    rfl

def From (h : Heap S) (id : Option ObjectId) (cost : Nat) :=
  ∀ seen fuel, cost ≤ fuel → Ends h {base := id,seen := seen} fuel

theorem drain {cost : Nat} (node : h.node i = some o)
    (parent : From h o.prototype cost) (id : c.base = some i)
    (enough : cost + (c.keys o).length + 1 ≤ fuel) : Ends h c fuel := by
  generalize left : c.keys o = keys at enough
  induction keys generalizing c fuel with
  | nil =>
    cases fuel with
    | zero => exact False.elim (Nat.not_succ_le_zero _ enough)
    | succ fuel =>
      exact Ends.skip (.parent id node left) (parent c.seen fuel (Nat.le_of_succ_le_succ enough))
  | cons k ks ih =>
    cases fuel with
    | zero => exact False.elim (Nat.not_succ_le_zero _ enough)
    | succ fuel =>
      have bound : cost + ks.length + 1 ≤ fuel := Nat.le_of_succ_le_succ enough
      have sent : Ends h (c.pending ks) fuel := ih id rfl bound
      have marked : Ends h (c.mark k ks) fuel := ih id rfl bound
      by_cases old : recorded k c.seen = true
      · exact Ends.skip (.visited id node left (recorded_iff.mp old)) sent
      have fresh : k ∉ c.seen := fun mem => old (recorded_iff.mpr mem)
      cases desc : o.own (.string k) with
      | none => exact Ends.skip (.removed id node left fresh desc) sent
      | some d =>
        cases visible : d.enumerable with
        | false => exact Ends.skip (.hidden id node left fresh desc visible) marked
        | true => exact Ends.emit (.visible id node left fresh desc visible) marked

theorem from_node {cost : Nat} (node : h.node i = some o) (parent : From h o.prototype cost) :
    From h (some i) (cost + capacity h) := by
  intro seen fuel enough
  apply drain node parent rfl
  exact Nat.le_trans (Nat.succ_le_succ (Nat.add_le_add_left (covered node width) cost)) enough

theorem depth {key n} (path : Search h i key n none) :
    From h (some i) (capacity h * n + 1) := by
  induction n generalizing i with
  | zero => cases path
  | succ n ih =>
    rw [Nat.mul_succ,Nat.add_right_comm]
    cases path with
    | missing node _ last =>
      apply from_node node
      rw [last]
      exact fun _ _ le => stop rfl (Nat.le_trans (Nat.succ_pos _) le)
    | parent node _ link rest =>
      apply from_node node
      rw [link]
      exact ih rest

theorem total (linked : h.Linked) (acyclic : h.Acyclic) (valid : h.Valid (some i))
    (enough : budget h ≤ fuel) :
    ∃ ks, run still fuel h (start i) = some (ks,h) ∧ ks.Nodup ∧
      ∀ name, name ∈ ks ↔ Visible h (some i) name := by
  obtain ⟨ks,ok⟩ := depth (to_null linked acyclic valid) [] fuel enough
  exact ⟨ks,ok,((sound ok).exact i).2⟩

end JsProof.Objects.ForIn
