import FlowClassConfirm

/-! A read-only unit command is completely specified by its accepted
    start states together with equality of the final state. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.Linear


theorem Confirms.of_runs {S : Type} {x : Code S Unit} {s : S} {ok : Bool}
    (agree : ∀ t, Runs machine x s () t ↔ ok = true ∧ t = s) :
    Confirms s x ok := by
  unfold Confirms
  cases b : ok with
  | true => exact runs_iff.mp ((agree s).mpr ⟨b,rfl⟩)
  | false =>
    cases step : effect x s with
    | none => rfl
    | some pair =>
      obtain ⟨_,t⟩ := pair
      have yes := ((agree t).mp (runs_iff.mpr step)).1
      rw [b] at yes
      cases yes

end JsProof.Flow.Linear
