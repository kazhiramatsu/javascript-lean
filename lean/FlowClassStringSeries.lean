import FlowClassStringStatement

/-! The relational proof carries an independent event list. Executing
    its conversion derivation reconstructs those exact events, and
    sequencing preserves the call's post-state across observations. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringScripts.StringFlow
open Objects
open Flow.Linear (effect sequence fetch insist machine emit expectTrue Confirms)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate (receiving allowed allow found given)
open Flow.Linear.Commands (receipt)
open Values (Text Datum Number)
open PrimitiveHome (key)
variable {M : Type} {lib : Library M} {m : Flow.StringPlan.Methods State}

theorem step_iff {h s t} : step lib h s = some t ↔ Step lib h s t := by
  refine ⟨step_sound,?_⟩
  intro seen
  cases seen with
  | bind eq => exact eq
  | capture hit => rw [step,hit]; rfl
  | typeOf hit => rw [step,hit]; rfl
  | @read _ d read =>
    rw [step,read]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [ite_eq_left ((Harness.same_iff d d).mpr rfl)]
    rfl
  | invoke input method permitted args exec _ observed =>
    rw [step,input]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [method]
    dsimp only [Option.bind_some]
    rw [ite_eq_left permitted,arguments_iff.mpr args]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [exec.run]
    dsimp only [Option.bind_some]
    rw [ite_eq_left (observed_iff.mpr observed)]
    rfl

theorem command_iff (ok : Flow.StringPlan.Models m lib.ops) {s h t} :
    Flow.Runs machine (command m lib s) h () t ↔ Step lib h s t :=
  (Flow.Linear.Commands.exact_run (command_effect ok s h)).trans step_iff

def Trace (m : Flow.StringPlan.Methods State) (lib : Library M) (h : World)
    (ss : Program) (u : World) :=
  Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (Flow.Series.compile (command m lib) ss) h)
    (Flow.VM.start (.done ()) u)

theorem append {h ss tail u} :
    Trace m lib h (ss ++ tail) u ↔ ∃ t, Trace m lib h ss t ∧ Trace m lib t tail u :=
  Flow.Series.trace_append

theorem trace_run (ok : Flow.StringPlan.Models m lib.ops) {h ss u} :
    Trace m lib h ss u ↔ run lib h ss = some u :=
  Flow.Linear.Commands.series_trace (run := step lib) (walk := run lib)
    (command_effect ok) (fun _ => rfl) (fun _ _ _ => rfl) ss

theorem trace_iff (ok : Flow.StringPlan.Models m lib.ops) {h ss u} :
    Trace m lib h ss u ↔ Runs lib h ss u := by
  refine ⟨fun ran => runs ((trace_run ok).mp ran),?_⟩
  rw [Trace,Flow.VM.execution_iff]
  intro proof
  induction proof with
  | nil => exact Flow.Series.empty.mpr rfl
  | cons head _ ih => exact Flow.Series.cons.mpr ⟨_,(command_iff ok).mpr head,ih⟩

def Complete (m : Flow.StringPlan.Methods State) (lib : Library M) (ss : Program) :=
  lib.Specified ∧ calls ss = true ∧ ∃ u, Trace m lib initial ss u

theorem complete_iff (ok : Flow.StringPlan.Models m lib.ops) {ss} :
    Complete m lib ss ↔ Verified lib ss :=
  ⟨fun ⟨spec,hit,_,run⟩ => ⟨spec,hit,_,(trace_iff ok).mp run⟩,
   fun ⟨spec,hit,_,ran⟩ => ⟨spec,hit,_,(trace_iff ok).mpr ran⟩⟩

end JsProof.Test262.StringScripts.StringFlow
