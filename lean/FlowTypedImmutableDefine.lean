import FlowTypedImmutableOwn
import FlowTypedCallbackWriteDefine
import Test262TypedImmutableDefineAt
import FlowLinearAsk

/-! Indexed DefineOwnProperty dispatches on a valid location first.
Locked cells use the result of ValidateAndApplyPropertyDescriptor
with extensible set to false and perform no value coercion. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ImmutableDefineFlow
open Objects.TypedArrays.Immutable (Protection)
open Objects (Descriptor Heap Key)
open Values (Number Datum)
open TypedArrayIndex (Snapshot locate route)
open Flow.Linear (Code fetch effect)
open Flow.Linear.Query (eval)
open DataViewFlow (Trace)
variable {S : Type} {a : Snapshot} {k : Key} {h : Heap S} {lock : Protection}
  {n : Number} {i : Nat}
open Objects.Properties (Fields)
open TypedArrayWrite (Layout State Primitive fromHeap fromView)
variable {fields : Fields} {c : Layout} {hook : Primitive S} {s t : State S}
  {reply : Objects.Completion Bool}

def defineAt (lock : Protection) (hook : Primitive S) (c : Layout) (n : Number)
    (fields : Fields) : Code (State S) (Objects.Completion Bool) :=
  .read fun s =>
    match TypedArrayWrite.position (c.record s) n with
    | none => .done (.normal false)
    | some _ =>
      if lock c.view.buffer then
        Flow.Linear.ask (ImmutableProbe.descriptor lock (c.snapshot s) n) fun desc =>
          .done (.normal (Objects.Properties.validate false desc fields).isSome)
      else TypedWriteComposition.defineAt hook c n fields

theorem defineAt_eq (lock : Protection) (hook : Primitive S) (c : Layout) (n : Number)
    (fields : Fields) (s : State S) : effect (defineAt lock hook c n fields) s =
      TypedImmutableIndex.defineAt lock hook c s n fields := by
  rw [defineAt,effect,TypedImmutableIndex.defineAt]
  cases TypedArrayWrite.position (c.record s) n with
  | none => rfl
  | some _ =>
    cases lock c.view.buffer with
    | false => exact TypedWriteComposition.defineAt_eq ..
    | true =>
      simp only [ite_true,eq_self]
      rw [Flow.Linear.ask_eq,ImmutableProbe.descriptor_eq]
      rfl

def define (lock : Protection) (hook : Primitive S) (c : Layout) (k : Key) (fields : Fields) :
    Code (State S) (Objects.Completion Bool) :=
  fetch (route k) fun
    | .numeric n => defineAt lock hook c n fields
    | .ordinary => .blocked "ordinary key"

theorem define_iff :
    Trace (define lock hook c k fields) s reply t ↔
      TypedImmutableIndex.define lock hook c s k fields = some (reply,t) := by
  rw [Trace,Flow.Linear.trace_iff,define,Flow.Linear.lookup,TypedImmutableIndex.define]
  cases route k with
  | none => rfl
  | some tag =>
    cases tag with
    | ordinary => rfl
    | numeric n =>
      change effect (defineAt lock hook c n fields) s = _ ↔ _
      rw [defineAt_eq]
      rfl

end JsProof.Test262.ImmutableDefineFlow
