import JModelTemplateDivision
import Test262TemplateSteps

/-!
Distinguish division probes over the script store from evaluation
order checks over both a script store and a fresh template registry.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.TemplateStepFile
open Test262 Test262.TemplateSteps
open AsyncMachine (Ends)

def Evidence : TemplateSteps.Program → Prop
  | .division ps => ps ≠ [] ∧ ∃ t,
      Ends (Flow.Series.compile TemplateDivision.check ps) (Division.initial ps) () t
  | .order p => TemplateOrder.Evidence p

theorem effects {p : TemplateSteps.Program} : Evidence p ↔ Effects p := by
  cases p with
  | order => exact TemplateOrder.observed
  | division ps =>
    refine and_congr Iff.rfl (exists_congr fun _ => ?_)
    rw [Ends,Flow.Linear.store_trace,TemplateDivision.run_eq,Division.run_iff]

theorem file {W Q R : Type} (sys : Flow.System W Q R) (s : W) {strict : Bool} {src : String} :
    TemplateSteps.Pass strict src ↔
      Accepted sys s TemplateSteps.lex TemplateSteps.parse strict src Evidence := by
  rw [accepted_iff]
  exact ⟨fun ⟨ts,p,h,r,d⟩ => ⟨ts,p,h,r,effects.mpr d⟩,
    fun ⟨ts,p,h,r,d⟩ => ⟨ts,p,h,r,effects.mp d⟩⟩

end JsProof.JSCert.Registered.TemplateStepFile
