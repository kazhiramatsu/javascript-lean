import Test262DynamicConstructionQuery

set_option backward.match.sparseCases false
namespace JsProof.Test262.DynamicConstruction
open DynamicFunction (Form Scalar)

structure Program where
  build : Build
  actuals : List Scalar
  use : Form
  claims : List Claim
  deriving Repr, Lean.ToExpr

def check (p : Program) : Bool :=
  match compile p.build with
  | none => false
  | some c =>
    match run c p.actuals p.use with
    | some (v,h) => p.claims.all (accepts h v)
    | none => false

def Verified (p : Program) : Prop :=
  ∃ c v h, Compiled p.build c ∧ Performed c p.actuals p.use v h ∧
    ∀ claim ∈ p.claims, Observed h v claim.query claim.goal

theorem every {h value claims} (ok : List.all claims (accepts h value) = true) :
    ∀ c ∈ claims, Observed h value c.query c.goal := by
  induction claims with
  | nil => intro c m; cases m
  | cons x xs ih =>
    obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp ok
    intro c m
    cases m with
    | head => exact accepted first
    | tail _ member => exact ih rest c member

theorem verified {p : Program} (ok : check p = true) : Verified p := by
  unfold check at ok
  cases formed : compile p.build with
  | none => rw [formed] at ok; cases ok
  | some c =>
    simp only [formed] at ok
    cases done : run c p.actuals p.use with
    | none => rw [done] at ok; cases ok
    | some result =>
      rcases result with ⟨v,h⟩
      rw [done] at ok
      exact ⟨c,v,h,compiled formed,performed done,every ok⟩

end JsProof.Test262.DynamicConstruction
