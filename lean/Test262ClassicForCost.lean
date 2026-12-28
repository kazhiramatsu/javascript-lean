import Test262ClassicForRules

/-!
The implementation counts tests, including the final false test.
Relate the budget to an unfuelled execution. Successful executions
have one cost and one outcome, and all smaller budgets fail.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ClassicFor
open ForOf (Exit Fault Scalar)
open JsProof.Objects.Properties (truthy)

variable {S : Type}

inductive Trace (m : Loop S) (labels : List String) :
    Nat → Next S → Final S → Prop
  | done : Trace m labels 0 (.done r) r
  | next : Tick m labels v s q → Trace m labels n q r →
      Trace m labels (n+1) (.more v s) r

def Execution (m : Loop S) (labels : List String) (n : Nat) (s : S) (r : Final S) :=
  ∃ here, Begin m s here ∧ Trace m labels n here r

variable {m : Loop S} {labels : List String}
  {s : S} {prior : Scalar} {p q : Next S}
variable {n k : Nat} {r t : Final S}

theorem Trace.replay (tr : Trace m labels n p r) (ok : n ≤ k) : execute m labels k p = some r := by
  induction tr generalizing k with
  | done => cases k <;> rfl
  | next tick _ ih =>
    cases k with
    | zero => exact False.elim (Nat.not_succ_le_zero _ ok)
    | succ k =>
      rw [execute,tick.evaluate]
      exact ih (Nat.le_of_succ_le_succ ok)

theorem Trace.insufficient (tr : Trace m labels n p r) (bad : k < n) :
    execute m labels k p = none := by
  induction tr generalizing k with
  | done => exact absurd bad (Nat.not_lt_zero _)
  | next tick _ ih =>
    cases k with
    | zero => rfl
    | succ k =>
      rw [execute,tick.evaluate]
      exact ih (Nat.lt_of_succ_lt_succ bad)

theorem execute_iff : execute m labels k p = some r ↔ ∃ n, n ≤ k ∧ Trace m labels n p r := by
  refine ⟨?_,fun ⟨_,ok,tr⟩ => tr.replay ok⟩
  induction k generalizing p with
  | zero =>
    cases p with
    | done x =>
      intro h
      cases h
      exact ⟨0,Nat.zero_le _,.done⟩
    | more => exact fun h => nomatch h
  | succ k ih =>
    cases p with
    | done x =>
      intro h
      cases h
      exact ⟨0,Nat.zero_le _,.done⟩
    | more v s =>
      rw [execute]
      intro eq
      obtain ⟨_,enough,tr⟩ := ih eq
      exact ⟨_,Nat.succ_le_succ enough,.next (tick_iff.mp rfl) tr⟩

theorem run_iff : run m labels k s = some r ↔ ∃ n, n ≤ k ∧ Execution m labels n s r := by
  rw [run,execute_iff]
  constructor
  · rintro ⟨n,ok,tr⟩
    exact ⟨n,ok,_,begin_iff.mp rfl,tr⟩
  · rintro ⟨n,ok,p,b,tr⟩
    rw [begin_iff.mpr b]
    exact ⟨n,ok,tr⟩

theorem Execution.exact (h : Execution m labels n s r) (budget : Nat) :
    (run m labels budget s = some r ↔ n ≤ budget) ∧
    (run m labels budget s = none ↔ budget < n) := by
  obtain ⟨p,start,tr⟩ := h
  rw [run,begin_iff.mpr start]
  rcases Nat.lt_or_ge budget n with small | ok
  · rw [tr.insufficient small]
    exact ⟨⟨fun no => (nomatch no),fun no => absurd no (Nat.not_le.mpr small)⟩,
      ⟨fun _ => small,fun _ => rfl⟩⟩
  · rw [tr.replay ok]
    exact ⟨⟨fun _ => ok,fun _ => rfl⟩,
      ⟨fun no => (nomatch no),fun no => absurd no (Nat.not_lt.mpr ok)⟩⟩

theorem Execution.deterministic (h : Execution m labels n s r) (g : Execution m labels k s t) :
    n = k ∧ r = t := by
  have left := (h.exact n).1.mpr (Nat.le_refl _)
  have right := (g.exact k).1.mpr (Nat.le_refl _)
  have first : n ≤ k := Nat.not_lt.mp (fun low => by
    have hit := (h.exact k).2.mpr low
    rw [right] at hit
    cases hit)
  have agree := Option.some.inj (((h.exact k).1.mpr first).symm.trans right)
  cases agree
  exact ⟨Nat.le_antisymm first ((g.exact n).1.mp left),rfl⟩

end JsProof.Test262.ClassicFor
