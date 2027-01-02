import FlowTypedArrayVisitsTable
import Test262TypedSetContent

/-! Reuse the helper's ordered VM table for the element-first
predicates in typed array copies and TypedArray.prototype.set. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
namespace JsProof.Test262.TypedArrayVisits
open Objects.TypedArrays (Element)
open TypedArrayFamily (Factory Visits)
open TypedSetContent (Roster roster)
open DataViewFlow (Trace)
open Flow.Linear (Code)
variable {fs : List Factory} {kinds : List Element}
  {step : Factory → Element → Code Unit Unit} {ok : Element → Factory → Prop}

theorem roster_iff (one : ∀ f e, Trace (step f e) () () () ↔ ok e f) :
    Trace (table step kinds fs) () (expected kinds fs) () ↔ Roster ok kinds fs := by
  rw [table_iff (good := fun f e => ok e f) one]
  constructor
  · rintro ⟨_,all⟩
    exact roster fun e member f hit => TypedArrayFamily.visits_iff.mp (all f hit) e member
  · intro rows
    refine ⟨rfl,?_⟩
    induction rows with
    | done => exact fun _ no => nomatch no
    | next found _ ih =>
      intro f member
      cases member with
      | head => exact found
      | tail _ remaining => exact ih _ remaining

def rosterCheck (step : Factory → Element → Code Unit Unit) (kinds : List Element)
    (fs : List Factory) : Code Unit Unit :=
  (table step kinds fs).bind fun log =>
    if log = expected kinds fs then .done () else .blocked "unexpected helper visits"

theorem rosterCheck_iff (one : ∀ f e, Trace (step f e) () () () ↔ ok e f) :
    Trace (rosterCheck step kinds fs) () () () ↔ Roster ok kinds fs := by
  rw [rosterCheck,Trace,Flow.VM.execution_iff,Flow.Runs.bind_iff,← roster_iff one]
  constructor
  · rintro ⟨log,⟨⟩,visits,done⟩
    by_cases same : log = expected kinds fs
    · rw [same] at visits; exact Flow.VM.execution_iff.mpr visits
    · rw [ite_eq_right same] at done; cases done
  · intro visits
    exact ⟨_,(),Flow.VM.execution_iff.mp visits,by rw [ite_eq_left rfl]; exact .done⟩

end JsProof.Test262.TypedArrayVisits
