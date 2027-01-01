import FlowLinearOptional
import Test262TypedArrayWriteState

/-! ToPrimitive can alter the view before numeric conversion. Thread the
returned store through all three completions. No element index or buffer
byte is inspected before conversion finishes. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.TypedWriteComposition
open TypedArrayWrite
open Flow.Linear (Code effect sequence fetch lookup_eq continue_eq store store_iff)
open Values (Datum Number)
variable {S : Type} {c : Layout} {hook : Primitive S} {s t : TypedArrayWrite.State S}
  {v : Objects.Value} {n : Values.Number}

def primitive (hook : Primitive S) : Objects.Value →
    Code (TypedArrayWrite.State S) (Objects.Completion Datum)
  | .primitive x => .done (.normal x)
  | .symbol _ => .done .typeError
  | .object id => .action (hook id) "no primitive conversion"

theorem primitive_eq (hook : Primitive S) (v : Objects.Value) (s : TypedArrayWrite.State S) :
    effect (primitive hook v) s = raw hook s v := by
  cases v with
  | primitive | symbol => rfl
  | object i => exact Flow.Linear.action (hook i) _ s

def cast (hook : Primitive S) (c : Layout) (v : Objects.Value) :
    Code (TypedArrayWrite.State S) (Objects.Completion Datum) :=
  (primitive hook v).bind fun result =>
    match result with
    | .normal d => fetch (scalar (isBig c.view.element) d) .done
    | .typeError => .done .typeError
    | .throwValue x => .done (.throwValue x)

theorem cast_eq (hook : Primitive S) (c : Layout) (v : Objects.Value)
    (s : TypedArrayWrite.State S) : effect (cast hook c v) s = convert hook c s v := by
  rw [cast,sequence,primitive_eq,convert]
  apply continue_eq
  rintro ⟨result,u⟩
  cases result with
  | typeError | throwValue => rfl
  | normal d => apply lookup_eq; intro; rfl

theorem cast_iff {answer : Objects.Completion Datum} :
    Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (cast hook c v) s)
      (Flow.VM.start (.done answer) t) ↔ Converted hook c s v (answer,t) := by
  rw [Flow.Linear.trace_iff,cast_eq,convert_iff]

end JsProof.Test262.TypedWriteComposition
