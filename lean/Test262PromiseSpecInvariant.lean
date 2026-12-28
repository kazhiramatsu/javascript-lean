import Test262PromiseSpec

/-!
All derivations from the initial store preserve fresh allocation and
carry a reason for each tracked rejection, even if the client fails.
-/

set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.PromiseSpec
open Async (Outcome Job Promise State)
open AsyncEdge (Driver World)
variable {K D : Type}

variable {m n : Machine K} {op : Command K}

/-- A handle outside the allocated range cannot be observed. Tracking is
reserved for a concrete rejection, so an unresolved cell is never tracked. -/
structure Valid (m : Machine K) : Prop where
  absent : ∀ i, m.fresh ≤ i → m.slot i = none
  reason : ∀ i, m.tracked i → ∃ r, m.slot i = some (.settled r) ∧ r.isRejection = true

theorem initial : Valid ({} : Machine K) :=
  ⟨fun _ _ => rfl,fun _ h => False.elim h⟩

theorem Valid.allocated (ok : Valid m) {i p} (found : m.slot i = some p) : i < m.fresh := by
  apply Nat.lt_of_not_ge
  intro ge
  rw [ok.absent i ge] at found
  cases found

theorem Valid.absent_pending (ok : Valid m) {i ks} (p : m.slot i = some (.pending ks)) :
    ¬ m.tracked i := by
  intro h
  obtain ⟨r,settled,_⟩ := ok.reason i h
  rw [p] at settled
  cases settled

theorem Valid.update (ok : Valid m) {i p}
    (missing : ¬ m.tracked i) (size : Nat) (le : m.fresh ≤ size) (lt : i < size) :
    Valid {m.write i p with fresh := size} := by
  constructor
  · intro j ge
    have ne : j ≠ i := Nat.ne_of_gt (Nat.lt_of_lt_of_le lt ge)
    exact (ite_eq_right ne).trans (ok.absent j (Nat.le_trans le ge))
  · intro j h
    have ne : j ≠ i := fun eq => missing (eq ▸ (show m.tracked j from h))
    obtain ⟨r,found,why⟩ := ok.reason j h
    exact ⟨r,(ite_eq_right ne).trans found,why⟩

theorem Action.valid (a : Action m op n) (ok : Valid m) : Valid n := by
  cases a with
  | create =>
    have missing : ¬ m.tracked m.fresh := by
      intro h
      obtain ⟨_,found,_⟩ := ok.reason m.fresh h
      exact (Nat.lt_irrefl _) (ok.allocated found)
    exact ok.update missing _ (Nat.le_succ _) (Nat.lt_succ_self _)
  | watch pending =>
    have lt := ok.allocated pending
    exact ok.update (ok.absent_pending pending) _ (Nat.le_refl _) lt
  | ready settled => exact ⟨ok.absent,fun j h => ok.reason j h.2⟩
  | @first i ks r pending _ =>
    have lt := ok.allocated pending
    have write := ok.update (p := .settled r)
      (ok.absent_pending pending) m.fresh (Nat.le_refl _) lt
    refine ⟨write.absent,?_⟩
    intro j h
    rcases h with ⟨eq,why,_⟩ | old
    · exact ⟨r,ite_eq_left eq,why⟩
    · exact write.reason j old
  | repeated => exact ok

theorem Segment.valid {ops} (h : Segment m ops n) (ok : Valid m) : Valid n := by
  induction h with
  | nil => exact ok
  | cons head _ ih => exact ih (head.valid ok)

theorem Drain.final {c : Client K D} {x jobs z} (run : Drain c x m jobs z n)
    (ok : Valid m) : Valid n ∧ n.queue = [] := by
  induction run with
  | idle empty => exact ⟨ok,empty⟩
  | next _ _ effects _ ih => exact ih (effects.valid ⟨ok.absent,ok.reason⟩)

theorem Evaluate.final {c : Client K D} {jobs z} (run : Evaluate c jobs z n) :
    Valid n ∧ n.queue = [] := by
  obtain ⟨_,_,_,_,init,body⟩ := run
  exact body.final (init.valid initial)

end JsProof.Test262.PromiseSpec
