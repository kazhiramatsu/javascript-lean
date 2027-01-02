import FlowClassMatchSnapshotRun

/-! The executable branch obtains both the exact final heap and the script assertion. -/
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

def Checked (p : Program) := p.source.valid = true ∧ ∃ t, Trace p true [] t

theorem check_iff : Checked p ↔ check p = true := by
  rw [check,Bool.and_eq_true]
  constructor
  · rintro ⟨valid,t,run⟩
    rw [canonical.mp run]
    exact ⟨valid,rfl⟩
  rintro ⟨valid,yes⟩
  cases hit : execute p with
  | none => rw [hit] at yes; cases yes
  | some t => exact ⟨valid,t,canonical.mpr hit⟩

theorem Checked.complete (ok : Checked p) : Complete p := by
  obtain ⟨valid,t,run⟩ := ok
  exact ⟨valid,[],t,weaken run⟩

end JsProof.Test262.RegExpMatchSnapshot.SnapshotFlow
