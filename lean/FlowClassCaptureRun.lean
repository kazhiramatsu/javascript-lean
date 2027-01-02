import FlowClassCaptureInspect
import FlowClassCaptureSetup

/-! Run the compiled context matcher. Only a normal result carrying a
    match object can enter the final inspection. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpCaptureReset.ResetFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence fetch machine Confirms expectTrue)
open Flow.Linear.Commands (receipt)
open StringScripts (World)
open StringScripts.StringFlow (Code V fire fires allocate)
open RegExpIterator (globalId)
open PrimitiveHome (key)
open RegExpMatch.AccessFlow (path path_effect check_effect)
open RegExpUnit (indexKey inputKey)
open RegExpArray.ArrayFlow (sample sample_effect compareAt compare_effect loopAt loop_effect)

def invoke (p : Program) (rx : RegExpContext.Literal) (i : ObjectId) :=
  RegExpContext.ContextFlow.run rx.rule i .exec (.text p.subject)

def finish (p : Program) : Objects.Completion RegExpCore.AnswerId → Code Unit
  | .normal (some j) => verify p j
  | _ => .blocked "expected a match array"

def program (p : Program) : Code Unit :=
  fetch (RegExpContext.literal p.source) fun rx =>
    (prepare p).bind fun i => (invoke p rx i).bind (finish p)

theorem program_effect (p) :
    effect (program p) RegExpContext.initial = (run p).map receipt := by
  rw [program,run]
  apply Flow.Linear.Gate.found
  intro rx
  apply Flow.Linear.Gate.value (prepare_effect p rx)
  intro i h
  apply Flow.Linear.Gate.value (RegExpContext.ContextFlow.run_effect ..)
  intro out t
  cases out with
  | normal res =>
    cases res with
    | some j => exact verify_effect p j t
    | none => rfl
  | typeError | throwValue => rfl

def Trace (p : Program) (u : World) :=
  Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (program p) RegExpContext.initial)
    (Flow.VM.start (.done ()) u)

theorem trace_iff {p u} : Trace p u ↔ run p = some u :=
  Flow.Linear.Commands.trace (program_effect p)

end JsProof.Test262.RegExpCaptureReset.ResetFlow
