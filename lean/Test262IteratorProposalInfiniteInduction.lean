import Test262IteratorProposalInfiniteMove

/-! A closed form for the minimum fuel of includes on this generator.
The first matching yield triggers IteratorClose without another request. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.IteratorProposalInfinite
open Objects
open Iteration.Proposal (Cursor Notice scan respond receive Visits visited)
open Assignment.Closing (close_iff)

def cursor (n : Nat) : Cursor := .finding (num n) (.finite 0)

def Found (n remaining : Nat) (h : Memory) :=
  ∃ t : Memory, t.extra.count = n+1 ∧ t.extra.closed = true ∧
    ∀ fuel, scan hooks record fuel (cursor n) h =
      if remaining < fuel then some (.normal .found,t) else none

theorem complete {h : Memory} {n : Nat} (safe : n ≤ 2^53) (linked : Linked h)
    (live : h.extra.closed = false) (remaining : Nat) (distance : h.extra.count + remaining = n) :
    Found n remaining h := by
  induction remaining generalizing h with
  | zero =>
    have eq : h.extra.count = n := distance
    have step := moved live (eq ▸ safe)
    have hit := (equal_iff (eq ▸ safe) safe).mpr eq
    refine ⟨(leave (emitted h).2).2,congrArg Nat.succ eq,rfl,?_⟩
    intro fuel
    cases fuel with
    | zero => rfl
    | succ k =>
      have yes : respond (cursor n) (.item (num h.extra.count)) = .closeMatch := by
        rw [cursor,respond,receive,hit]
        rfl
      rw [scan,step.run]
      dsimp only [Bind.bind,Option.bind]
      rw [yes,ite_eq_left (Nat.succ_pos k)]
      exact close_iff.mpr (closing (link linked))
  | succ k ih =>
    have below : h.extra.count < n := distance ▸ Nat.lt_add_of_pos_right (Nat.succ_pos k)
    have step := moved live (Nat.le_trans (Nat.le_of_lt below) safe)
    have miss : ArraySearch.equal .includes (num h.extra.count) (num n) = false :=
      Bool.eq_false_iff.mpr (fun hit => Nat.ne_of_lt below
        ((equal_iff (Nat.le_trans (Nat.le_of_lt below) safe) safe).mp hit))
    have more : respond (cursor n) (.item (num h.extra.count)) = .more (cursor n) := by
      rw [cursor,respond,receive,miss]
      rfl
    have closer : (emitted h).2.extra.count + k = n := by
      change h.extra.count.succ + k = n
      rw [Nat.succ_add]
      exact distance
    obtain ⟨t,count,closed,nextStep⟩ := ih (link linked) rfl closer
    refine ⟨t,count,closed,?_⟩
    intro fuel
    cases fuel with
    | zero => rfl
    | succ j =>
      rw [scan,step.run]
      dsimp only [Bind.bind,Option.bind]
      rw [more]
      have tail := nextStep j
      cases Nat.lt_or_ge k j with
      | inl lower =>
        rw [ite_eq_left lower] at tail
        rw [ite_eq_left (Nat.succ_lt_succ lower)]
        exact tail
      | inr upper =>
        rw [ite_eq_right (Nat.not_lt.mpr upper)] at tail
        rw [ite_eq_right (Nat.not_lt.mpr (Nat.succ_le_succ upper))]
        exact tail

theorem from_zero {n : Nat} (safe : n ≤ 2^53) : Found n n home :=
  complete safe initial_link rfl n (Nat.zero_add n)

theorem reached {n : Nat} (safe : n ≤ 2^53) :
    ∃ t : Memory, t.extra.count = n+1 ∧ t.extra.closed = true ∧
      Visits hooks record (cursor n) home (.normal .found,t) ∧
      ∀ fuel ≤ n, scan hooks record fuel (cursor n) home = none := by
  obtain ⟨t,count,closed,iff⟩ := from_zero safe
  exact ⟨t,count,closed,visited ((iff (n+1)).trans (ite_eq_left (Nat.lt_succ_self n))),
    fun fuel small => (iff fuel).trans (ite_eq_right (Nat.not_lt.mpr small))⟩

end JsProof.Test262.IteratorProposalInfinite
