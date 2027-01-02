import FlowClassStringCallbackStep

/-! Run declarations and all assertions in a single world. Both success
    criteria use the same nonempty action list and final state. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringCallback.CallFlow
open Objects
open Flow (Runs)
open Flow.Linear (machine effect sequence fetch expectTrue Confirms)
open StringScripts (World State proto)
open StringScripts.StringFlow (Code V OutcomeCode fire fires allocate)
open Values (Text)
open Strings.Replacement (Mode)
variable {h t : World}
variable {port : Port} {body : Callback}

def program (p : Program) : Code Unit :=
  (declarePlan p.functions).bind fun env => Flow.Series.compile (action env) p.actions

def ScriptTrace (p : Program) (t : World) :=
  Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (program p) StringScripts.initial)
    (Flow.VM.start (.done ()) t)

theorem trace_iff {p} :
    ScriptTrace p t ↔ ∃ env h, Declared p.functions StringScripts.initial env h ∧
      Sequence env p.actions h t := by
  rw [ScriptTrace,Flow.VM.execution_iff,program,Runs.bind_iff]
  exact ⟨fun ⟨_,_,first,last⟩ =>
      ⟨_,_,declare_iff.mp first,visits_iff.mp (Flow.VM.execution_iff.mpr last)⟩,
    fun ⟨_,_,first,last⟩ =>
      ⟨_,_,declare_iff.mpr first,Flow.VM.execution_iff.mp (visits_iff.mpr last)⟩⟩

def Complete (p : Program) := p.actions.isEmpty = false ∧ ∃ t, ScriptTrace p t

theorem complete_iff {p} : Complete p ↔ Verified p := by
  constructor
  · rintro ⟨active,t,hit⟩
    obtain ⟨_,_,ready,ran⟩ := trace_iff.mp hit
    exact ⟨active,_,_,t,ready,ran⟩
  rintro ⟨active,_,_,t,ready,ran⟩
  exact ⟨active,t,trace_iff.mpr ⟨_,_,ready,ran⟩⟩

theorem sequence_iff {env xs} : StringCallback.sequence env xs h = some t ↔
    Sequence env xs h t := by
  refine ⟨sequenced,?_⟩
  intro seen
  induction seen with
  | done => rfl
  | next first _ ih => rw [StringCallback.sequence,step_iff.mpr first];exact ih

theorem check_iff {p} : Complete p ↔ check p = true := by
  rw [complete_iff]
  refine ⟨?_,verified⟩
  rintro ⟨active,_,_,_,decl,seen⟩
  rw [check,declared_iff.mpr decl]
  dsimp only
  rw [active,sequence_iff.mpr seen]
  rfl

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (DataViewNumericScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Complete p

theorem pass_iff {strict effective} : Pass strict effective ↔ StringCallback.Pass strict effective :=
  ⟨fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mp w⟩,
   fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mpr w⟩⟩

end JsProof.Test262.StringCallback.CallFlow
