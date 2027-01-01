import FlowClassArrayStatement

/-! Whole scripts compose through the exact heap at any instruction
    boundary, including the point where an expected RangeError was caught. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayScripts.ArrayFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence fetch insist machine emit)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate (receiving allowed allow found given)
open Flow.Linear.Commands (receipt)

def Path (h : Realm) (ss : List Statement) (t : Realm) : Prop :=
  Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (Flow.Series.compile command ss) h)
    (Flow.VM.start (.done ()) t)

theorem append {h xs ys t} :
    Path h (xs ++ ys) t ↔ ∃ mid, Path h xs mid ∧ Path mid ys t :=
  Flow.Series.trace_append

theorem path_iff {h ss t} : Path h ss t ↔ Sequence h ss t :=
  (Flow.Linear.Commands.series_trace (walk := execute) command_effect
    (fun _ => rfl) (fun _ _ _ => rfl) ss).trans (execute_iff h ss t)

theorem caught_at {h xs setup op msg expected ys t} :
    Path h (xs ++ .caught setup op msg expected :: ys) t ↔
      expected = true ∧ ∃ before ready failed, Path h xs before ∧
        Runs machine (resetBinding setup) before () ready ∧
        Runs machine (rejected op) ready () failed ∧ Path failed ys t := by
  rw [append]
  constructor
  · rintro ⟨before,first,rest⟩
    rw [Path,Flow.VM.execution_iff,Flow.Series.compile,Runs.bind_iff] at rest
    obtain ⟨⟨⟩,failed,hit,last⟩ := rest
    obtain ⟨ok,ready,a,b⟩ := caught.mp hit
    exact ⟨ok,before,ready,failed,first,a,b,Flow.VM.execution_iff.mpr last⟩
  · rintro ⟨ok,before,ready,failed,first,a,b,last⟩
    refine ⟨before,first,?_⟩
    rw [Path,Flow.VM.execution_iff,Flow.Series.compile,Runs.bind_iff]
    exact ⟨(),failed,caught.mpr ⟨ok,ready,a,b⟩,Flow.VM.execution_iff.mp last⟩

def Checked (ss : List Statement) : Prop :=
  ss.any usesArray = true ∧ ss.any asserts = true ∧ ∃ t, Path initial ss t

theorem checked_iff {ss} : Checked ss ↔ Completes ss := by
  constructor
  · rintro ⟨used,tested,t,ran⟩
    exact ⟨used,tested,t,path_iff.mp ran⟩
  · rintro ⟨used,tested,t,ran⟩
    exact ⟨used,tested,t,path_iff.mpr ran⟩

def Pass (strictMode : Bool) (effective : String) : Prop :=
  ∃ ts ss, LexedWith lexAll strictMode effective ts ∧
    parse ts = some ss ∧ ss ≠ [] ∧ Checked ss

theorem pass_iff {strictMode effective} :
    Pass strictMode effective ↔ ArrayScripts.Pass strictMode effective := by
  constructor
  · rintro ⟨ts,ss,lexed,parsed,ne,ran⟩
    exact ⟨ts,ss,lexed,parsed,ne,checked_iff.mp ran⟩
  · rintro ⟨ts,ss,lexed,parsed,ne,ran⟩
    exact ⟨ts,ss,lexed,parsed,ne,checked_iff.mpr ran⟩

end JsProof.Test262.ArrayScripts.ArrayFlow
