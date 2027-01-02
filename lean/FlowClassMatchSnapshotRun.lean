import FlowClassMatchSnapshotIterate

/-! The specification permits extra allocations in each result. The canonical run fixes them and also checks receiver separation. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpMatchSnapshot.SnapshotFlow
open Objects
open Values (Text Datum)
open Flow (Runs)
open Flow.Linear (machine effect sequence isolate expectTrue Confirms)
open RegExpContext.ContextFlow (Plan heapCell allocate_effect)
open RegExpMatch (Site Literal regular literalId)
open RegExpMatch.SpeciesFlow (Handler Handles startWith start_with register register_effect
  record record_result set_effect snapshot SetsUp Returned returned_iff)
open RegExpMatchAll (Matcher)
open StringScripts (World)
open StringScripts.StringFlow (Code V allocate tick tick_effect)
open RegExpExec (lastKey)
open RegExpMatchReject (put)
variable {p : Program} {x : Literal} {b : Body} {h t : World} {d : Datum}
  {a : Action} {q : RegExpMatchAll.Result}
open RegExpSteps.StepFlow (Sequence Schedule comparePlan flexible_iff exact_iff)
variable {pads : Schedule} {exactIds : Bool} {site : Site Body}

def Complete (p : Program) := p.source.valid = true ∧ ∃ pads t, Trace p false pads t

theorem complete_iff : Complete p ↔ Verified p := by
  constructor
  · rintro ⟨valid,pads,t,run⟩
    obtain ⟨s,r,h,c,u,made,called,compiled,inspected,walk⟩ := trace_iff.mp run
    exact ⟨valid,s,r,h,c,u,t,made,called,compiled,reviewed.mp inspected,
      flexible_iff.mp ⟨pads,walk⟩⟩
  rintro ⟨valid,s,r,h,c,u,t,made,called,compiled,inspected,compared⟩
  obtain ⟨pads,walk⟩ := flexible_iff.mpr compared
  exact ⟨valid,pads,t,trace_iff.mpr ⟨s,r,h,c,u,made,called,compiled,
    reviewed.mpr inspected,walk⟩⟩

theorem weaken (ok : Trace p true pads t) : Trace p false pads t := by
  obtain ⟨s,r,h,c,u,made,called,compiled,inspected,walk⟩ := trace_iff.mp ok
  exact trace_iff.mpr ⟨s,r,h,c,u,made,called,compiled,
    reviewed.mpr (applied (reviewed_exact.mp inspected)),walk⟩

theorem canonical : Trace p true [] t ↔ execute p = some t := by
  rw [trace_iff]
  constructor
  · rintro ⟨s,r,h,c,u,made,called,compiled,inspected,walk⟩
    rw [execute,made]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [RegExpMatch.SpeciesFlow.executed_iff.mp called]
    dsimp only [Option.bind_some]
    rw [compiled]
    dsimp only [Option.bind_some]
    rw [reviewed_exact.mp inspected]
    exact exact_iff.mp walk
  intro ok
  obtain ⟨s,made,tail⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨out,h⟩,called,tail⟩ := Assign.bind_some_iff.mp tail
  cases out with
  | typeError | throwValue => cases tail
  | normal r =>
    obtain ⟨c,compiled,seen⟩ := Assign.bind_some_iff.mp tail
    obtain ⟨u,inspected,compared⟩ := Assign.bind_some_iff.mp seen
    exact ⟨s,r,h,c,u,made,RegExpMatch.Site.executed called,compiled,
      reviewed_exact.mpr inspected,exact_iff.mpr compared⟩

end JsProof.Test262.RegExpMatchSnapshot.SnapshotFlow
