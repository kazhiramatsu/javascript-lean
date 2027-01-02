import FlowClassRegExpMatchDrive
import FlowClassChoiceSeries

/-! Each row has a separate list of allocation choices. Concatenation
    exposes the joint heap and consumes exactly the prefix of choices. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpMatchIterator.MatchFlow
open Objects
open Flow (Runs)
open Flow.Linear (machine)
open RegExpMatch (initial)
open RegExpSteps.StepFlow (Schedule)
open StringScripts (World)
variable {h t : World} {x : Row} {xs ys : List Row} {p : List Schedule}

abbrev History := Flow.ChoiceSeries.Trace row []

theorem append : History p h (xs ++ ys) t ↔
    ∃ u, History p h xs u ∧ History (p.drop xs.length) u ys t :=
  Flow.ChoiceSeries.append

theorem exact_history : History [] h xs t ↔ run h xs = some t := by
  induction xs generalizing h with
  | nil =>
    rw [History,Flow.ChoiceSeries.empty,run]
    exact ⟨fun eq => by cases eq;rfl,fun eq => by cases eq;rfl⟩
  | cons a xs ih =>
    rw [History,Flow.ChoiceSeries.cons,run,Assign.bind_some_iff]
    exact ⟨fun ⟨u,step,tail⟩ => ⟨u,exact_row.mp step,ih.mp tail⟩,
      fun ⟨u,step,tail⟩ => ⟨u,exact_row.mpr step,ih.mpr tail⟩⟩

theorem flexible_history : (∃ p, History p h xs t) ↔ RegExpMatchIterator.Trace h xs t := by
  induction xs generalizing h with
  | nil =>
    constructor
    · rintro ⟨_,ran⟩
      cases Flow.ChoiceSeries.empty.mp ran
      exact .nil
    intro done
    cases done
    exact ⟨[],Flow.ChoiceSeries.empty.mpr rfl⟩
  | cons a xs ih =>
    constructor
    · rintro ⟨_,ran⟩
      obtain ⟨u,first,last⟩ := Flow.ChoiceSeries.cons.mp ran
      exact .cons (flexible_row.mp ⟨_,first⟩) (ih.mp ⟨_,last⟩)
    intro done
    cases done with
    | cons first last =>
      obtain ⟨p,row⟩ := flexible_row.mpr first
      obtain ⟨ps,tail⟩ := ih.mpr last
      exact ⟨p::ps,Flow.ChoiceSeries.cons.mpr ⟨_,row,tail⟩⟩

end JsProof.Test262.RegExpMatchIterator.MatchFlow
