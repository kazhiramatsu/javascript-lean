import FlowLinear

/-!
Observe a partial subprogram in private storage. Both successful
results and absent results are data here. The calling rule must
explicitly choose whether to commit, roll back, or block. This is
only for specifications with an explicit case for the missing result.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Flow.Linear


variable {A W S : Type} {x : Code S A} {s t : S} {w z : W} {a : A}

def snapshot (s : S) : Code S A → Code W (Option (A × S))
  | .done a => .done (some (a,s))
  | .blocked _ => .done none
  | .read k => .read fun _ => snapshot s (k s)
  | .write t k => snapshot t k
  | .request q _ => nomatch q

theorem snapshot_eq (s : S) (x : Code S A) (w : W) :
    effect (snapshot s x) w = some (effect x s,w) := by
  induction x generalizing s with
  | done | blocked => rfl
  | read k ih => exact ih s s
  | write t k ih => exact ih t
  | request q _ => exact nomatch q

theorem snapshot_success :
    Runs machine (snapshot s x) w (some (a,t)) z ↔ Runs machine x s a t ∧ w = z := by
  rw [runs_iff,runs_iff,snapshot_eq,Option.some.injEq,Prod.mk.injEq]

theorem snapshot_absent :
    Runs machine (snapshot s x) w none z ↔ (∀ a t, ¬ Runs machine x s a t) ∧ w = z := by
  rw [runs_iff,snapshot_eq,Option.some.injEq,Prod.mk.injEq]
  constructor
  · rintro ⟨bad,same⟩
    exact ⟨(fun _ _ done => by cases bad.symm.trans (runs_iff.mp done)),same⟩
  · rintro ⟨bad,rfl⟩
    refine ⟨?_,rfl⟩
    cases eq : effect x s with
    | none => rfl
    | some pair =>
      obtain ⟨a,t⟩ := pair
      exact False.elim (bad _ _ (runs_iff.mpr eq))

theorem implementation_eq {f : Effect.Step S A}
    (impl : Effect.Implements machine x f) (s : S) :
    effect x s = f s := by
  cases eq : effect x s with
  | none =>
    cases done : f s with
    | none => rfl
    | some pair =>
      obtain ⟨a,t⟩ := pair
      cases eq.symm.trans (runs_iff.mp (impl.mpr done))
  | some pair =>
    obtain ⟨a,t⟩ := pair
    exact (impl.mp (runs_iff.mpr eq)).symm

end JsProof.Flow.Linear
