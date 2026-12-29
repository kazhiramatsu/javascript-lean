import Test262NumericUnitsInteger

/-!
Prove a closed counter invariant. Only the first 123 counter transitions require finite Boolean computation. Every later transition is symbolic.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.NumericUnits
open JsProof.Values
open NumericPrefix (Call Policy)
open NumericText (Digits digit scan power)
open NumericSpaces (Steps)

/-- Number of probes completed before the body at i. The interval endpoints
are inclusive on the excluded digit and letter ranges. -/
def count (op : Kind) (i : Nat) : Nat :=
  if i < 48 then i else if i ≤ 57 then 48 else
    match op with
    | .floating => i-10
    | .integer =>
      if i < 65 then i-10 else if i ≤ 90 then 55 else
        if i < 97 then i-36 else if i ≤ 122 then 61 else i-62

def delta (op : Kind) (i : Nat) := if tests op i then 1 else 0

def check (op : Kind) (i : Nat) := decide (count op (i+1) = count op i + delta op i)

theorem ascii (op : Kind) : NumericSpaces.checks (check op) 0 123 = true := by
  cases op <;> kernel_rfl

theorem above (lo : 123 ≤ u) (op : Kind) :
    tests op u = true ∧ count op u = u - (if op = .integer then 62 else 10) := by
  have l1 := Nat.le_trans (by decide : 48 ≤ 123) lo
  have l2 := Nat.lt_of_lt_of_le (by decide : 57 < 123) lo
  have l3 := Nat.le_trans (by decide : 65 ≤ 123) lo
  have l4 := Nat.lt_of_lt_of_le (by decide : 90 < 123) lo
  have l5 := Nat.le_trans (by decide : 97 ≤ 123) lo
  have l6 : 122 < u := lo
  cases op with
  | floating =>
    constructor
    · rw [tests,Bool.or_eq_true]
      exact Or.inr (decide_eq_true l2)
    · rw [count,ite_eq_right (Nat.not_lt_of_ge l1),ite_eq_right (Nat.not_le_of_lt l2)]
      rfl
  | integer =>
    constructor
    · rw [tests,Bool.or_eq_true]
      exact Or.inr (decide_eq_true l6)
    · rw [count,ite_eq_right (Nat.not_lt_of_ge l1),ite_eq_right (Nat.not_le_of_lt l2)]
      rw [ite_eq_right (Nat.not_lt_of_ge l3),ite_eq_right (Nat.not_le_of_lt l4),
        ite_eq_right (Nat.not_lt_of_ge l5),ite_eq_right (Nat.not_le_of_lt l6)]
      rfl

theorem update (op : Kind) (i : Nat) : count op (i+1) = count op i + delta op i := by
  cases Nat.lt_or_ge i 123 with
  | inl lt =>
    exact of_decide_eq_true ((NumericSpaces.checks_iff _ _ _).mp (ascii op) i (Nat.zero_le _) lt)
  | inr lo =>
    obtain ⟨hit,eq⟩ := above lo op
    rw [(above (Nat.le_trans lo (Nat.le_succ i)) op).2,eq,delta,ite_eq_left hit]
    exact Nat.succ_sub (Nat.le_trans (by cases op <;> decide) lo)

theorem bound (op : Kind) (i : Nat) : count op i ≤ i := by
  induction i with
  | zero => exact Nat.le_refl 0
  | succ i ih =>
    rw [update]
    apply Nat.add_le_add ih
    rw [delta]
    split <;> decide

theorem totals :
    count .floating 65536 = 65526 ∧ count .integer 65536 = 65474 := by
  exact ⟨rfl,rfl⟩

end JsProof.Test262.NumericUnits
