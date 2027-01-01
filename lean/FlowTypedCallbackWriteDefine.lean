import FlowTypedCallbackWriteIndexed
import Test262TypedArrayWriteDefine

/-! DefineOwnProperty checks the index and descriptor before it can
convert a value. In contrast, indexed assignment on the same receiver
uses put directly and rechecks the index after conversion. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.TypedWriteComposition
open TypedArrayWrite
open Flow.Linear (Code effect sequence fetch lookup_eq continue_eq store store_iff)
open Values (Datum Number)
variable {S : Type} {c : Layout} {hook : Primitive S} {s t : TypedArrayWrite.State S}
  {v : Objects.Value} {n : Values.Number}
open Objects.Properties (Fields)
variable {d : Fields} {key : Objects.Key}

def defineAt (hook : Primitive S) (c : Layout) (n : Values.Number) (d : Fields) :
    Code (TypedArrayWrite.State S) (Objects.Completion Bool) := .read fun s =>
  match position (c.record s) n with
  | none => .done (.normal false)
  | some _ =>
    if permits d then
      match d.value with
      | none => .done (.normal true)
      | some v => put hook c n v
    else .done (.normal false)

theorem defineAt_eq (hook : Primitive S) (c : Layout) (n : Values.Number) (d : Fields)
    (s : TypedArrayWrite.State S) :
    effect (defineAt hook c n d) s = TypedArrayWrite.defineAt hook c s n d := by
  rw [defineAt,effect,TypedArrayWrite.defineAt]
  cases position (c.record s) n with
  | none => rfl
  | some i =>
    cases permits d with
    | false => rfl
    | true =>
      cases d.value with
      | none => rfl
      | some v => exact put_eq hook c n v s

def define (hook : Primitive S) (c : Layout) (key : Objects.Key) (d : Fields) :
    Code (TypedArrayWrite.State S) (Objects.Completion Bool) :=
  fetch (TypedArrayUpdate.numeric key) fun n => defineAt hook c n d

theorem define_eq (hook : Primitive S) (c : Layout) (key : Objects.Key) (d : Fields)
    (s : TypedArrayWrite.State S) :
    effect (define hook c key d) s = defineIndexed hook c s key d := by
  rw [define,Flow.Linear.lookup,TypedArrayUpdate.numeric,defineIndexed]
  cases TypedArrayIndex.route key with
  | none => rfl
  | some route =>
    cases route with
    | ordinary => rfl
    | numeric n => exact defineAt_eq hook c n d s

theorem define_iff {answer : Objects.Completion Bool} :
    Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (define hook c key d) s)
      (Flow.VM.start (.done answer) t) ↔ defineIndexed hook c s key d = some (answer,t) := by
  rw [Flow.Linear.trace_iff,define_eq]

end JsProof.Test262.TypedWriteComposition
