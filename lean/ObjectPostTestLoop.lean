import Init

/-! Finite executions of post-test loops. A body either exits with a
result or continues from its updated state. A missing step or exhausted
budget remains outside the model. No termination premise is imposed on
the callback. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.PostTest
variable {σ α : Type}

inductive Action (α : Type) where
  | again
  | exit (value : α)

abbrev Step (σ α : Type) := σ → Option (Action α × σ)

def run (step : Step σ α) : Nat → σ → Option (α × σ)
  | 0,_ => none
  | n+1,h => match step h with
    | none => none
    | some (.exit a,t) => some (a,t)
    | some (.again,t) => run step n t

inductive Ran (R : σ → Action α → σ → Prop) : σ → α → σ → Prop where
  | stop : R h (.exit a) t → Ran R h a t
  | next : R h .again t → Ran R t a u → Ran R h a u

def Graph (step : Step σ α) (h : σ) (a : Action α) (t : σ) :=
  step h = some (a,t)

theorem ran {step : Step σ α} {R : σ → Action α → σ → Prop}
    (spec : ∀ {h k t}, step h = some (k,t) → R h k t)
    (ok : run step n h = some (a,t)) : Ran R h a t := by
  induction n generalizing h with
  | zero => cases ok
  | succ n ih =>
    rw [run] at ok
    split at ok
    next => cases ok
    next eq => cases ok;exact .stop (spec eq)
    next eq => exact .next (spec eq) (ih ok)

theorem enough {step : Step σ α} (ok : Ran (Graph step) h a t) :
    ∃ m, ∀ n, m ≤ n → run step n h = some (a,t) := by
  induction ok with
  | stop last =>
    refine ⟨1,?_⟩
    intro n ge
    cases n with
    | zero => exact False.elim (Nat.not_succ_le_zero 0 ge)
    | succ n => unfold Graph at last;rw [run,last]
  | next first _ ih =>
    obtain ⟨m,stable⟩ := ih
    refine ⟨m+1,?_⟩
    intro n ge
    cases n with
    | zero => exact False.elim (Nat.not_succ_le_zero m ge)
    | succ n =>
      unfold Graph at first
      rw [run,first]
      exact stable n (Nat.le_of_succ_le_succ ge)

theorem available {step : Step σ α} :
    (∃ n, run step n h = some (a,t)) ↔ Ran (Graph step) h a t := by
  constructor
  · rintro ⟨_,hit⟩
    exact ran (fun x => x) hit
  · intro ok
    obtain ⟨m,stable⟩ := enough ok
    exact ⟨m,stable m (Nat.le_refl _)⟩

theorem unique {step : Step σ α} (p : run step m h = some (a,t))
    (q : run step n h = some (b,u)) : a = b ∧ t = u := by
  obtain ⟨i,l⟩ := enough (available.mp ⟨m,p⟩)
  obtain ⟨j,r⟩ := enough (available.mp ⟨n,q⟩)
  have both := (l (i+j) (Nat.le_add_right _ _)).symm.trans (r (i+j) (Nat.le_add_left _ _))
  cases both
  exact ⟨rfl,rfl⟩

end JsProof.Objects.PostTest
