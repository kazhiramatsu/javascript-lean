import FlowClassCollectorBasic

/-! A linear post-test loop has at most one terminating result over all budgets. Step refinement preserves every terminating run at the same budget. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.PostSchedule
open Objects.PostTest (Action Within Ran run)
variable {S Q R A : Type} {sys : System S Q R} {body : Plan S Q R (Action A)}
  {h t : S} {a : A} {n : Nat} {relation : S → Action A → S → Prop}

theorem refine_steps {second : Plan S Q R (Action A)}
    (step : ∀ {h action t}, Runs sys body h action t → Runs sys second h action t)
    (exec : Runs sys (schedule body n) h a t) :
    Runs sys (schedule second n) h a t := by
  induction n generalizing h with
  | zero => cases exec
  | succ n ih =>
    obtain ⟨out,u,head,tail⟩ := Runs.bind_iff.mp exec
    refine Runs.bind_iff.mpr ⟨out,u,step head,?_⟩
    cases out with
    | exit => exact tail
    | again => exact ih tail

open Linear (Code effect machine sequence runs_iff)
variable {script : Code S (Action A)}

theorem scheduled (script : Code S (Action A)) (n h) :
    effect (schedule script n) h = run (effect script) n h := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih =>
    rw [schedule,sequence,run]
    rcases effect script h with _|⟨(_|_),u⟩ <;> try rfl
    exact ih _

theorem unique {m b u} (first : Runs machine (schedule script n) h a t)
    (second : Runs machine (schedule script m) h b u) : a = b ∧ t = u := by
  rw [runs_iff,scheduled] at first second
  exact Objects.PostTest.unique first second

end JsProof.Flow.PostSchedule
