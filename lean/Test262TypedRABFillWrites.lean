import Test262TypedArrayWriteReadback

/-!
Commit precisely the converted value from a successful fill plan.
Each lane reuses the integer-indexed mutation rule. The guard rejects
an index if representing it as a Number would lose the intended lane.
Other lanes and the ordinary heap are preserved at every step.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABFill
open Values Objects

open TypedArrayWrite (Layout State Mutation commit commit_iff position position_iff)
open TypedArrayIndex (Valid)
variable {S : Type}

def writeRange (c : Layout) (x : Datum) (s : State S) (i : Nat) :
    Nat → Option (State S)
  | 0 => some s
  | n+1 => do
    guard (decide (position (c.record s) (.ofNat i) = some i))
    let t ← commit c s (.ofNat i) x
    writeRange c x t (i+1) n

inductive Writes (c : Layout) (x : Datum) : State S → Nat → Nat → State S → Prop
  | done : Writes c x s i 0 s
  | next : Valid (c.record s) (.ofNat i) i →
      Mutation c s (.ofNat i) x t → Writes c x t (i+1) n u → Writes c x s i (n+1) u

variable {c : Layout} {s t : State S} {i n j : Nat} {x : Datum}

theorem writes_iff : writeRange c x s i n = some t ↔ Writes c x s i n t := by
  constructor
  · intro run
    induction n generalizing i s with
    | zero => cases run;exact .done
    | succ n ih =>
      obtain ⟨_,g,rest⟩ := Assign.bind_some_iff.mp run
      obtain ⟨u,step,rest⟩ := Assign.bind_some_iff.mp rest
      rw [guard] at g
      split at g
      next ok =>
        exact .next (position_iff.mp (of_decide_eq_true ok))
          (commit_iff.mp step) (ih rest)
      next bad => cases g
  · intro ok
    induction ok with
    | done => rfl
    | next hit wrote _ tail =>
      rw [writeRange,guard,decide_eq_true (position_iff.mpr hit)]
      exact Assign.bind_some_iff.mpr ⟨(),rfl,Assign.bind_some_iff.mpr
        ⟨_,commit_iff.mpr wrote,tail⟩⟩

theorem Writes.frame (writes : Writes c x s i n t) :
    t.capacity = s.capacity ∧ t.heap = s.heap ∧
      (∀ b k, b ≠ c.view.buffer → t.bytes b k = s.bytes b k) := by
  induction writes with
  | done => exact ⟨rfl,rfl,fun _ _ _ => rfl⟩
  | next _ step _ ih =>
    exact ⟨ih.1.trans step.frame.1,ih.2.1.trans step.frame.2.1,fun b k ne =>
      (ih.2.2 b k ne).trans (step.frame.2.2 b k ne)⟩

theorem Writes.outside (writes : Writes c x s i n t) (away : j < i ∨ i+n ≤ j) :
    (c.snapshot t).value j = (c.snapshot s).value j := by
  induction writes with
  | done => rfl
  | @next _ i _ n _ valid step _ ih =>
    have ne : i ≠ j := by
      cases away with
      | inl lt => exact Nat.ne_of_gt lt
      | inr ge => exact Nat.ne_of_lt (Nat.lt_of_lt_of_le
          (Nat.lt_add_of_pos_right (Nat.succ_pos n)) ge)
    refine Eq.trans (ih ?_) (step.other valid ne)
    rcases away with lt | ge
    · exact .inl (Nat.lt_trans lt (Nat.lt_succ_self _))
    · rw [Nat.add_assoc,Nat.add_comm 1]
      exact .inr ge

theorem Writes.inside (writes : Writes c x s i n t)
    (lo : i ≤ j) (hi : j < i+n) {y : Datum}
    (encoded : ByteConversions.Encoded (TypedArrayResize.format c.view.element)
      (TypedArrayIndex.converted c.view.element x) y) :
    (c.snapshot t).value j = .primitive y := by
  induction writes with
  | done => exact (Nat.not_lt_of_ge lo hi).elim
  | @next _ i _ n _ valid step rest ih =>
    rcases Nat.eq_or_lt_of_le lo with same | lt
    · subst j
      exact (rest.outside (.inl (Nat.lt_succ_self _))).trans ((step.readback valid).mpr encoded)
    · apply ih lt
      rw [Nat.add_assoc,Nat.add_comm 1]
      exact hi
end JsProof.Test262.TypedRABFill
