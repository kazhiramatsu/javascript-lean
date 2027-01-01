import FlowTypedCallbackWriteElement
import Test262TypedArrayUpdateObserve
import Test262TypedArrayWriteSet

/-! Same-receiver indexed assignment. A successful numeric routing never
calls the ordinary descriptor handler, even for an invalid index. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.TypedWriteComposition
open TypedArrayWrite
open Flow.Linear (Code effect sequence fetch lookup_eq continue_eq store store_iff)
open Values (Datum Number)
variable {S : Type} {c : Layout} {hook : Primitive S} {s t : TypedArrayWrite.State S}
  {v : Objects.Value} {n : Values.Number}
variable {key : Objects.Key}

def indexed (hook : Primitive S) (c : Layout) (key : Objects.Key) (v : Objects.Value) :
    Code (TypedArrayWrite.State S) (Objects.Completion Bool) :=
  fetch (TypedArrayUpdate.numeric key) fun n => put hook c n v

theorem indexed_eq (hook : Primitive S) (call : Objects.Calls S) (c : Layout)
    (key : Objects.Key) (v : Objects.Value) (s : TypedArrayWrite.State S) :
    effect (indexed hook c key v) s =
      setIndexed hook call c s key v (.object c.id) := by
  rw [indexed,Flow.Linear.lookup,TypedArrayUpdate.numeric,setIndexed]
  cases TypedArrayIndex.route key with
  | none => rfl
  | some route =>
    cases route with
    | ordinary => rfl
    | numeric n =>
      change effect (put hook c n v) s = setAt hook call c s key n v (.object c.id)
      rw [setAt,ite_eq_left rfl,put_eq]

theorem indexed_iff {answer : Objects.Completion Bool} :
    Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (indexed hook c key v) s)
      (Flow.VM.start (.done answer) t) ↔
    ∀ call, setIndexed hook call c s key v (.object c.id) = some (answer,t) := by
  rw [Flow.Linear.trace_iff]
  exact ⟨fun ran call => (indexed_eq hook call c key v s).symm.trans ran, fun all =>
    (indexed_eq hook (fun _ _ _ h => (.typeError,h)) c key v s).trans (all _)⟩

end JsProof.Test262.TypedWriteComposition
