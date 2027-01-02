import FlowClassMatchSnapshotAlias
import FlowClassRegExpStepFlexible

/-! A script must compile the matcher, execute the intermediate action, then drain that exact iterator. -/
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

def consume (p : Program) (exactIds : Bool) (pads : Schedule) (_site : Site Body)
    (q : RegExpMatchAll.Result) : Code Unit :=
  Flow.Linear.fetch (RegExpSteps.compile q.matcher) fun _ =>
    (review exactIds q p.action).bind fun _ => comparePlan q .active pads p.expected

theorem consume_iff : Runs machine (consume p exactIds pads site q) h () t ↔
    ∃ code u, RegExpSteps.compile q.matcher = some code ∧
      Runs machine (review exactIds q p.action) h () u ∧ Sequence q .active pads u p.expected t := by
  rw [consume,Flow.Linear.runs_iff,Flow.Linear.lookup]
  constructor
  · intro hit
    obtain ⟨code,compiled,rest⟩ := Assign.bind_some_iff.mp hit
    obtain ⟨_,u,first,last⟩ := Runs.bind_iff.mp (Flow.Linear.runs_iff.mpr rest)
    exact ⟨code,u,compiled,first,Flow.VM.execution_iff.mpr last⟩
  rintro ⟨code,u,compiled,first,last⟩
  rw [compiled]
  exact Flow.Linear.runs_iff.mp (.bind first (Flow.VM.execution_iff.mp last))

def Trace (p : Program) (exactIds : Bool) (pads : Schedule) (t : World) : Prop :=
  Returned (init p.source p.action) body invoke (.primitive (.text p.subject))
    (consume p exactIds pads) t

theorem trace_iff : Trace p exactIds pads t ↔
    ∃ site q h code u, prepare p.source p.action = some site ∧
      site.Executed invoke (.primitive (.text p.subject)) (.normal q,h) ∧
      RegExpSteps.compile q.matcher = some code ∧
      Runs machine (review exactIds q p.action) h () u ∧ Sequence q .active pads u p.expected t := by
  rw [Trace,returned_iff (prepared _ _) handles]
  constructor
  · rintro ⟨site,q,h,made,ran,seen⟩
    obtain ⟨code,u,rest⟩ := consume_iff.mp seen
    exact ⟨site,q,h,code,u,made,ran,rest⟩
  rintro ⟨site,q,h,code,u,made,ran,rest⟩
  exact ⟨site,q,h,made,ran,consume_iff.mpr ⟨code,u,rest⟩⟩

end JsProof.Test262.RegExpMatchSnapshot.SnapshotFlow
