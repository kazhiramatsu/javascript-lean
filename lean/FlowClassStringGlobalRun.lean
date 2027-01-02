import FlowClassStringGlobalInstall

/-! The script's this value is supplied as a String argument on the same heap. Conversion uses the new global method with its original receiver, then assigns the primitive text and checks both observations. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringGlobal.GlobalFlow
open Objects
open Objects.TopLevel
open Flow.Linear (machine fetch fetching insist insisting)
open StringScripts (World getter)
open StringScripts.StringFlow (V Code OutcomeCode fire fires)
open StringOverride.OverrideFlow (allocate allocation_iff methods models)

open StringCreation.CreationFlow (verify inspect_trace)
open StringHint.HintFlow (applyPlan apply_iff)

def invoke (strict : Bool) (p : Program) (i : ObjectId) : OutcomeCode V :=
  .read fun d =>
    applyPlan (realm d i p.body) (methods (installed i p.body)) false
      (.done ((Goal.script strict).thisValue 36))

theorem invoke_iff {strict p i h v t} :
    Flow.Runs machine (invoke strict p i) h v t ↔
      StringHint.Applied (realm h i p.body) h false (receiver strict) (v,t) := by
  rw [invoke,Flow.Runs.read_iff]
  exact apply_iff (r := realm h i p.body) fires (models (installed i p.body)) (fun _ => rfl)

def program (strict : Bool) (p : Program) : Code Unit :=
  (install p.dest).bind fun i =>
  (invoke strict p i).bind fun v =>
    insist (decide (v = .normal (.primitive (.text p.body)))) <|
    (assign p.dest (.primitive (.text p.body))).bind fun _ =>
      Flow.Series.compile (verify (.primitive (.text p.body))) p.tests

def Trace (strict : Bool) (p : Program) (w : World) : Prop :=
  Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (program strict p) start)
    (Flow.VM.start (.done ()) w)

theorem trace_iff {strict p w} : Trace strict p w ↔ Runs p strict w := by
  rw [Trace,Flow.VM.execution_iff]
  constructor
  · intro exec
    obtain ⟨i,d,ready,more⟩ := Flow.Runs.bind_iff.mp exec
    obtain ⟨a,b,j,c,one,two,fresh,distinct,bound⟩ := (install_iff strict).mp ready
    obtain ⟨v,e,call,later⟩ := Flow.Runs.bind_iff.mp more
    obtain ⟨eq,last⟩ := insisting.mp later
    have same := of_decide_eq_true eq
    subst v
    obtain ⟨_,f,result,seen⟩ := Flow.Runs.bind_iff.mp last
    have active := hook distinct d p.body strict
    exact ⟨a,b,i,j,c,d,e,f,one,two,fresh,bound,active.1,active.2,invoke_iff.mp call,
      (assign_iff strict).mp result,inspect_trace.mp seen⟩
  rintro ⟨a,b,i,j,c,d,e,f,one,two,fresh,bound,_,hit,applied,wrote,seen⟩
  exact .bind ((install_iff strict).mpr ⟨a,b,j,c,one,two,fresh,fresh_method hit,bound⟩)
    (.bind (invoke_iff.mpr applied) (insisting.mpr ⟨decide_eq_true rfl,
      .bind ((assign_iff strict).mpr wrote) (inspect_trace.mpr seen)⟩))

end JsProof.Test262.StringGlobal.GlobalFlow
