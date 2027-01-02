import FlowClassStringBuildCommand

/-! A compositional trace checks the entire source and records every
    successful statement boundary, including caught exceptions. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringBuild.BuildFlow
open Objects
open Flow.Linear (effect sequence fetch insist machine expectTrue Confirms)
open Flow.Linear.Commands (receipt)
open StringScripts (World State Argument)
open StringScripts.StringFlow (Code operand operand_effect arguments_effect bindName bind_effect
  readName harness plain plain_models)
open PrimitiveHome (key)

def Trace (h : World)
    (ss : Program) (u : World) :=
  Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (Flow.Series.compile command ss) h)
    (Flow.VM.start (.done ()) u)

theorem append {h ss tail u} :
    Trace h (ss ++ tail) u ↔ ∃ t, Trace h ss t ∧ Trace t tail u :=
  Flow.Series.trace_append

theorem trace_run {h ss u} :
    Trace h ss u ↔ run h ss = some u :=
  Flow.Linear.Commands.series_trace (run := step) (walk := run)
    (command_effect) (fun _ => rfl) (fun _ _ _ => rfl) ss

theorem trace_iff {h ss u} :
    Trace h ss u ↔ Runs h ss u := by
  refine ⟨fun ran => runs ((trace_run).mp ran),?_⟩
  rw [Trace,Flow.VM.execution_iff]
  intro proof
  induction proof with
  | nil => exact Flow.Series.empty.mpr rfl
  | cons head _ ih => exact Flow.Series.cons.mpr ⟨_,(command_iff).mpr head,ih⟩

def Complete (ss : Program) :=
  calls ss = true ∧ ∃ u, Trace StringScripts.initial ss u

theorem complete_iff {ss} : Complete ss ↔ Verified ss :=
  ⟨fun ⟨hit,_,run⟩ => ⟨hit,_,trace_iff.mp run⟩,
   fun ⟨hit,_,ran⟩ => ⟨hit,_,trace_iff.mpr ran⟩⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (DataViewNumericScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Complete p

theorem pass_iff {strict effective} : Pass strict effective ↔ StringBuild.Pass strict effective :=
  ⟨fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mp w⟩,
   fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mpr w⟩⟩

end JsProof.Test262.StringBuild.BuildFlow
