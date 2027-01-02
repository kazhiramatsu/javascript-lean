import FlowClassStringTrimConvert

/-! Replay the exact checker, including its entry and exit worlds. No implication from successful evaluation is used to supply the converse. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringTrimTypes.TypesFlow
open Objects
open Values (Text)
open Flow (Runs)
open Flow.Linear (machine effect sequence insist insisting expectTrue Confirms)
open StringScripts (World State getter)
open StringScripts.StringFlow (Code V OutcomeCode allocate fire fires)
open StringTrim.TrimFlow (borrow borrow_iff loan_iff First first_trim dispatch_iff)
open PrimitiveHome (key)

theorem observe_iff {p i h t} : observe p i h = some t ↔ Observed p i h t := by
  refine ⟨observed,?_⟩
  rintro ⟨u,s,a,b,took,mask,hit,called,cut⟩
  have first := first_iff.mpr ⟨a,b,mask,hit,called⟩
  obtain ⟨valid,same⟩ := (first_trim first).mp cut
  refine Assign.bind_some_iff.mpr ⟨u,loan_iff.mpr took,Assign.bind_some_iff.mpr
    ⟨(s,t),dispatch_iff.mpr ⟨first,valid⟩,?_⟩⟩
  dsimp only
  rw [guard,ite_eq_left same]
  rfl

def program (strict : Bool) (p : Program) : Code Unit :=
  (create strict p.source).bind (inspect p)

def Trace (strict : Bool) (p : Program) (t : World) : Prop :=
  Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (program strict p) initial)
    (Flow.VM.start (.done ()) t)

theorem trace_iff {strict p t} :
    Trace strict p t ↔ ∃ i h, Built strict p.source i h ∧ Observed p i h t := by
  rw [Trace,Flow.VM.execution_iff,program,Runs.bind_iff]
  exact ⟨fun ⟨i,h,made,seen⟩ => ⟨i,h,built_iff.mp made,inspect_iff.mp seen⟩,
    fun ⟨i,h,made,seen⟩ => ⟨i,h,built_iff.mpr made,inspect_iff.mpr seen⟩⟩

theorem exact_trace {strict p t} : Trace strict p t ↔ run strict p = some t := by
  rw [Trace,Flow.VM.execution_iff,program,Runs.bind_iff,run]
  constructor
  · rintro ⟨i,h,made,seen⟩
    rw [create_iff.mp made]
    exact observe_iff.mpr (inspect_iff.mp seen)
  intro done
  exact ⟨_,_,create_iff.mpr rfl,inspect_iff.mpr (observe_iff.mp done)⟩

end JsProof.Test262.StringTrimTypes.TypesFlow
