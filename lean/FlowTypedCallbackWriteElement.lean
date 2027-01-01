import FlowTypedCallbackWriteConversion
import Test262TypedArrayWriteElement

/-! Re-read the capacity after conversion. Invalid indices preserve that
state. A valid element write encodes the converted value before writing
the span in the buffer's chosen byte order. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.TypedWriteComposition
open TypedArrayWrite
open Flow.Linear (Code effect sequence fetch lookup_eq continue_eq store store_iff)
open Values (Datum Number)
variable {S : Type} {c : Layout} {hook : Primitive S} {s t : TypedArrayWrite.State S}
  {v : Objects.Value} {n : Values.Number}

def commit (c : Layout) (n : Values.Number) (d : Datum) :
    Code (TypedArrayWrite.State S) Unit := .read fun s =>
  match position (c.record s) n with
  | none => .done ()
  | some i => fetch (encode c d) fun encoded => .write (write c s i encoded.1) (.done ())

theorem commit_eq (c : Layout) (n : Values.Number) (d : Datum)
    (s : TypedArrayWrite.State S) : store (commit c n d) s = TypedArrayWrite.commit c s n d := by
  rw [commit,Flow.Linear.store_read,TypedArrayWrite.commit]
  cases position (c.record s) n with
  | none => rfl
  | some i => apply Flow.Linear.store_lookup; rintro ⟨_,_⟩; rfl

theorem commit_iff {d : Datum} :
    Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (commit c n d) s)
      (Flow.VM.start (.done ()) t) ↔ Mutation c s n d t := by
  rw [Flow.Linear.store_trace,commit_eq,TypedArrayWrite.commit_iff]

def put (hook : Primitive S) (c : Layout) (n : Values.Number) (v : Objects.Value) :
    Code (TypedArrayWrite.State S) (Objects.Completion Bool) :=
  (cast hook c v).bind fun result =>
    match result with
    | .normal d => (commit c n d).bind fun _ => .done (.normal true)
    | .typeError => .done .typeError
    | .throwValue x => .done (.throwValue x)

theorem put_eq (hook : Primitive S) (c : Layout) (n : Values.Number) (v : Objects.Value)
    (s : TypedArrayWrite.State S) : effect (put hook c n v) s = TypedArrayWrite.put hook c s n v := by
  rw [put,sequence,cast_eq,TypedArrayWrite.put]
  apply continue_eq
  rintro ⟨result,u⟩
  cases result with
  | typeError | throwValue => rfl
  | normal d =>
    dsimp only
    rw [Flow.Linear.resume,commit_eq]
    apply continue_eq; intro; rfl

theorem put_iff {answer : Objects.Completion Bool} :
    Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (put hook c n v) s)
      (Flow.VM.start (.done answer) t) ↔ ElementWrite hook c s n v (answer,t) := by
  rw [Flow.Linear.trace_iff,put_eq,TypedArrayWrite.put_iff]

end JsProof.Test262.TypedWriteComposition
