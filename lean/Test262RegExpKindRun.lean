import Test262RegExpKindInstance

/-! One intrinsic, fresh RegExp result, or error bound in a catch.
The same reference and heap are used throughout every observation. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpKind

structure Program where
  target : Target
  queries : List Query
  deriving Lean.ToExpr, Repr

def check (p : Program) :=
  match produce p.target with
  | some r => p.queries.all (query r)
  | none => false

inductive Observations (r : Frame) : List Query → Prop where
  | nil : Observations r []
  | cons : Observed r q → Observations r qs → Observations r (q :: qs)

def Verified (p : Program) := ∃ r, Produced p.target r ∧ Observations r p.queries

theorem observations (ok : qs.all (query r) = true) : Observations r qs := by
  induction qs with
  | nil => exact .nil
  | cons q qs ih =>
    rw [List.all_cons] at ok
    obtain ⟨one,more⟩ := Bool.and_eq_true_iff.mp ok
    exact .cons (observed one) (ih more)

theorem verified (ok : check p = true) : Verified p := by
  unfold check at ok
  split at ok
  next r found => exact ⟨r,produced found,observations ok⟩
  next => cases ok

end JsProof.Test262.RegExpKind
