import Test262LexicalForProbe

/-!
Every retained reference has a precise allocation site and observed return value. The formula includes the extra guard invocation even when no body iteration is entered.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.LexicalFor
open ForOf.Lexical (num)
open Values (Number)

theorem forecast_at {phase n base k i} (small : i < size phase n) :
    pick (forecast phase base n k) i = some (response phase base (k+i)) := by
  induction n generalizing k i with
  | zero =>
    cases phase with
    | guard =>
      cases i with
      | zero => rfl
      | succ i => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ small))
    | _ => exact False.elim (Nat.not_lt_zero _ small)
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ i =>
      have small' : i < size phase n := by
        cases phase <;> exact Nat.lt_of_succ_lt_succ small
      rw [forecast,pick,ih small',Nat.add_assoc,Nat.add_comm 1 i]

theorem read_map {α β : Type} {f : α → β} {xs i y}
    (h : pick (xs.map f) i = some y) : ∃ x, pick xs i = some x ∧ f x = y := by
  induction xs generalizing i with
  | nil => cases h
  | cons x xs ih =>
    cases i with
    | zero => exact ⟨x,rfl,Option.some.inj h⟩
    | succ i => exact ih h

theorem function_at {p n base i} (small : i < size p n) :
    let s := series p n base
    ∃ f, pick s.saved i = some f ∧ f.id = siteAt p i ∧
      f.fn.invoke s.current.cell.memory = some (.normal (num (valueAt p base i))) := by
  have h := forecast_at (base := base) (k := 0) small
  rw [Nat.zero_add,← history] at h
  obtain ⟨f,hit,out⟩ := read_map h
  exact ⟨f,hit,congrArg Prod.fst out,congrArg Prod.snd out⟩

theorem within {p n offset i} (bound : offset+n ≤ 2^53) (small : i < size p n) :
    valueAt p offset i ≤ 2^53 := by
  cases p with
  | initializer => exact Nat.le_trans (Nat.le_add_right _ _) bound
  | guard => exact Nat.le_trans (Nat.add_le_add_left (Nat.le_of_lt_succ small) offset) bound
  | body => exact Nat.le_trans (Nat.add_le_add_left (Nat.le_of_lt small) offset) bound
  | update =>
    rw [valueAt,Nat.add_assoc]
    exact Nat.le_trans (Nat.add_le_add_left small offset) bound

theorem formula {p n offset i e} (bound : offset+n ≤ 2^53) (small : i < size p n) :
    verify (series p n offset) e i = true ↔ e.value i ≤ 2^53 ∧ e.value i = valueAt p offset i := by
  obtain ⟨f,hit,_,answer⟩ := function_at (base := offset) small
  rw [verify,hit,Bool.and_eq_true,decide_eq_true_eq]
  change e.value i ≤ 2^53 ∧ accepts _ (f.fn.invoke _) = true ↔ _
  rw [answer,accepts_iff]
  constructor
  · rintro ⟨limit,eq⟩
    have same : num (e.value i) = num (valueAt p offset i) := by
      exact ForOf.Lexical.Answer.normal.inj (Option.some.inj eq.symm)
    exact ⟨limit,Number.natural_injective limit (within bound small)
      (Values.Datum.number.inj (Objects.Value.primitive.inj same))⟩
  · rintro ⟨limit,eq⟩
    rw [eq]
    exact ⟨within bound small,rfl⟩

end JsProof.Test262.LexicalFor
