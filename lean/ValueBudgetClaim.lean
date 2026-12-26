import ValueBudget
import ValueDecision

/- Relate the analyzer's evidence to a concrete machine run. A timeout
   on its own never supplies a refutation or an isolation failure. -/
set_option backward.match.sparseCases false

namespace JsProof.Values

def BudgetClaim (f : Function) (n : Nat) (v : Verdict) : Prop :=
  Claim f v ∧ match v with
  | .proved _ => ∀ x, Admits f x →
      drive (concrete x) n (.visit f.body []) = some (f.post.result x)
  | .refuted x => drive (concrete x) n (.visit f.body []) = some (f.actual x)
  | .blocked x => ∃ k, drive (concrete x) n (.visit f.body []) = some (.prototype k)
  | .empty => f.budget = 0
  | .unsupported | .unresolved => True

theorem budget_claim {f : Function} {v : Verdict} {n : Nat}
    (ok : f.body.all Atom.supported = true) (claim : Claim f v) (enough : f.budget ≤ n) :
    BudgetClaim f n v := by
  refine ⟨claim, ?_⟩
  cases v with
  | proved x => exact ((Function.budget_valid_iff ok).mp ⟨claim.2.1, enough⟩).2
  | refuted x => exact (Function.budget_iff ok).mp enough x claim.1.1
  | blocked x =>
    obtain ⟨k, run⟩ := claim.2.1
    exact ⟨k, drive_cost_iff.mpr
      ⟨(Function.budget_le_iff ok).mp enough x claim.1, exec_iff.mp run⟩⟩
  | empty =>
    apply Nat.eq_zero_of_le_zero
    apply (Function.budget_le_iff ok).mpr
    intro x hx
    exact False.elim (claim ⟨x, hx⟩)
  | unsupported | unresolved => exact True.intro

theorem analyze_budget (f : Function) {n : Nat} (enough : f.budget ≤ n) :
    BudgetClaim f n (analyze f) := by
  cases ok : f.body.all Atom.supported with
  | true => exact budget_claim ok (analyze_sound f) enough
  | false =>
    have bad : analyze f = .unsupported := by rw [analyze, ok]; rfl
    refine ⟨analyze_sound f, ?_⟩
    rw [bad]
    exact True.intro

end JsProof.Values
