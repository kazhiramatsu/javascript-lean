import FlowClassBorrowDirect
import FlowClassBorrowCommit

/-! On the Number text path, do not call the formatter until the
    brand check succeeds. The catch variant inspects the projected
    TypeError instance and the prototype in the error realm. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
namespace JsProof.Test262.BoxedMethod.MethodFlow
open Objects BoxedBrand
open Values (Datum Number)
open Flow.Linear (effect sequence fetch insist emit machine isolate)
open Flow (Runs)
open PrimitiveHome (key)

def probeError : Flow.Linear.Code (Heap Unit) Unit :=
  (read (fun _ _ _ h => (.typeError,h)) 1 "prototype" 0).bind fun _ =>
  (Flow.PrototypeGraph.contains 2 0).bind fun seen =>
  insist seen (.done ())

theorem probe_error : effect probeError errors = some ((),errors) := by
  rw [probeError,sequence,Flow.Linear.runs_iff.mp (read_iff.mpr
    (type_error_instance.1 (fun _ _ _ h => (.typeError,h))))]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [sequence,Flow.PrototypeGraph.contains_effect,type_error_instance.2]
  rfl

def observe (handler : Handler) (wanted : Error) (status : Output) : Code Unit :=
  match status,wanted with
  | .typeError,.typeError =>
    match handler with
    | .throws => .done ()
    | .caught => (isolate errors probeError).bind fun _ => .done ()
  | _,_ => .blocked "wrong completion kind"

theorem observe_iff {handler wanted status s t} :
    Runs machine (observe handler wanted status) s () t ↔
    Recognized handler wanted status ∧ s = t := by
  constructor
  · intro ran
    cases status <;> cases wanted <;> try cases ran
    cases handler with
    | throws => cases ran; exact ⟨.throws,rfl⟩
    | caught =>
      rw [Flow.Linear.runs_iff,observe,sequence,Flow.Linear.isolate_eq,probe_error] at ran
      cases ran
      exact ⟨.caught type_error_instance,rfl⟩
  · rintro ⟨ok,rfl⟩
    cases ok with
    | throws => exact .done
    | caught =>
      rw [Flow.Linear.runs_iff,observe,sequence,Flow.Linear.isolate_eq,probe_error]
      rfl

def applyLoan (m : Borrowed) (xs : List Objects.Value) (fmt : Format) :
    Code (Option Datum × Output) :=
  .read fun h =>
  let slot := unbox m.family h.extra.slots (.object freshId)
  match m with
  | .ordinary f =>
    (invokeDirect f freshId xs).bind fun result => .done (slot,result)
  | .numberText =>
    match slot with
    | some (.number n) => .done (slot,fmt n xs)
    | _ => .done (slot,.typeError)

theorem applied (m xs fmt h) :
    effect (applyLoan m xs fmt) h =
      some ((unbox m.family h.extra.slots (.object freshId),
        m.call h.extra.slots (.object freshId) xs fmt),h) := by
  cases m with
  | ordinary f =>
    dsimp only [applyLoan,effect,Borrowed.call]
    rw [sequence,invoke_effect]
    rfl
  | numberText =>
    dsimp only [applyLoan,effect,Borrowed.family,Borrowed.call]
    cases unbox .number h.extra.slots (.object freshId) with
    | none => rfl
    | some d => cases d <;> rfl

end JsProof.Test262.BoxedMethod.MethodFlow
