import FlowClassWordMember

/-! A helper sequence uses the same subject and validators at every call. Schedules describe only fresh allocations. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpWordFallback.BindingFlow
open Objects
open Flow.Linear (machine isolate)
open RegExpContext.ContextFlow (Plan heapCell)
open RegExpWord (Argument Binding Builtin Reloaded Compared Projects)
open RegExpWord.BindingFlow (Routine active reload reload_iff replace replace_iff
  project project_iff subject_valid)
open RegExpWord.WordFlow (walk history_iff)
open RegExpSteps.StepFlow (Schedule)
open StringScripts (World)
variable {p : Body} {b d : Binding} {a : Argument} {h : World} {xs ys : List Argument}

def History (p : Body) (b : Binding) (xs : List Argument) (d : Binding) :=
  ∃ choices, Flow.ChoiceSeries.Trace (helper p) [] choices b xs d

theorem history : History p b xs d ↔ Runs p b xs d := by
  induction xs generalizing b with
  | nil =>
    constructor
    · rintro ⟨_,seen⟩
      cases Flow.ChoiceSeries.empty.mp seen
      exact .done
    intro seen
    cases seen
    exact ⟨[],Flow.ChoiceSeries.empty.mpr rfl⟩
  | cons a xs ih =>
    constructor
    · rintro ⟨_,seen⟩
      obtain ⟨u,first,last⟩ := Flow.ChoiceSeries.cons.mp seen
      exact .cons (helper_iff.mp ⟨_,first⟩) (ih.mp ⟨_,last⟩)
    intro seen
    cases seen with
    | cons used rest =>
      obtain ⟨pads,first⟩ := helper_iff.mpr used
      obtain ⟨choices,last⟩ := ih.mpr rest
      exact ⟨pads::choices,Flow.ChoiceSeries.cons.mpr ⟨_,first,last⟩⟩

theorem split (ok : History p b (xs ++ ys) d) :
    ∃ u, History p b xs u ∧ History p u ys d := by
  obtain ⟨_,run⟩ := ok
  obtain ⟨u,first,last⟩ := Flow.ChoiceSeries.append.mp run
  exact ⟨u,⟨_,first⟩,⟨_,last⟩⟩

theorem append {u} (first : History p b xs u) (last : History p u ys d) :
    History p b (xs ++ ys) d := by
  apply history.mpr
  have ran := history.mp first
  clear first
  induction ran with
  | done => exact history.mp last
  | cons ok _ ih => exact .cons ok (ih last)

theorem final_binding (ok : History p b xs d) : d = xs.foldl Binding.argument b := by
  induction xs generalizing b with
  | nil =>
    obtain ⟨_,run⟩ := ok
    exact Flow.ChoiceSeries.empty.mp run
  | cons a xs ih =>
    obtain ⟨_,run⟩ := ok
    obtain ⟨u,step,last⟩ := Flow.ChoiceSeries.cons.mp run
    have eq := ih ⟨_,last⟩
    rw [agreement step] at eq
    exact eq

end JsProof.Test262.RegExpWordFallback.BindingFlow
