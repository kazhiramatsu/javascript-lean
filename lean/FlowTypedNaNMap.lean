import FlowLinearFetch
import FlowDataViewEvents
import FlowTypedCallbackTrace
import FlowLinearOptional
import Test262TypedNaNOriginMap

/-! The callback indexes the input with the old value of the captured
counter. A pending origin survives the return to the caller. The sink
associates that origin with its own output index. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.NaNFlow
open Flow.Linear (Code machine)
open DataViewFlow (Trace)
open Values (Datum Number)
open Objects.DataViews (Encoding History Admits replay Bytes)
open Objects.TypedArrays (Witness Element)
open TypedArrayFamily (Factory Features floats)
open TypedNaNCopy (column count nan)
variable {e : Element} {f : Factory} {le half : Bool}
  {log : History} {a b : Witness} {s t : Bytes} {n i : Nat}
open TypedNaNOrigin (Memory start Mapped)
open ByteConversions (atIndex)
open Flow.Linear (fetch insist effect lookup_eq continue_eq)
open GeneratorMeta (V)
variable {h t : Memory} {call : Objects.ArrayCallback.Invocation} {x : Datum}

def callback : Flow.Callback.Entry.Body TypedNaNOrigin.State Unit := fun _ _ =>
  .read fun h =>
    let i := h.extra.pos
    fetch (Compound.BinaryArithmetic.sum (.ofNat i) (.ofNat 1)) fun next =>
      insist (decide (next = Number.ofNat (i+1))) <|
        fetch (atIndex (column count) i) fun v =>
          .write {h with extra := {h.extra with pos := i+1,pending := some i}}
            (.done (.normal (.primitive v)))

theorem callback_eq (call : Objects.ArrayCallback.Invocation) (h : Memory) :
    effect (callback () call) h = TypedNaNOrigin.invoke h call := by
  rw [callback,effect,TypedNaNOrigin.invoke]
  apply lookup_eq;intro next
  rw [Flow.Linear.test]
  apply continue_eq;intro
  apply lookup_eq;intro
  rfl

theorem supported : Flow.Callback.Typed.Supports callback () TypedNaNOrigin.get TypedNaNOrigin.machine :=
  ⟨fun _ _ _ => rfl,callback_eq⟩

def MappedRun :=
  Flow.Callback.Typed.Trace callback () TypedNaNOrigin.get TypedNaNOrigin.machine TypedNaNOrigin.start TypedNaNOrigin.complete ∧
  TypedNaNOrigin.complete.heap.extra.writes.reverse = column count ∧
  TypedNaNOrigin.complete.heap.extra.origins.reverse = (List.range count).map (fun i => (i,i)) ∧
  TypedNaNOrigin.complete.result = .normal (.object TypedSpecies.resultId)

theorem mapped_iff : MappedRun ↔ Mapped :=
  ⟨fun ⟨walk,xs,origins,result⟩ =>
    ⟨(Flow.Callback.Typed.trace_iff supported).mp walk,xs,origins,result⟩,
    fun ok =>
    ⟨(Flow.Callback.Typed.trace_iff supported).mpr ok.traverse,ok.values,ok.roots,ok.returned⟩⟩

theorem consumed (run : Trace (callback () call) h (.normal (.primitive x)) t) (dst : Nat) :
    t.extra.pos = h.extra.pos + 1 ∧ t.extra.pending = some h.extra.pos ∧
      TypedNaNOrigin.emit t dst (.primitive x) =
        some (.normal (),{h with extra :=
          ⟨h.extra.pos+1,none,x::h.extra.writes,(dst,h.extra.pos)::h.extra.origins⟩}) := by
  rw [Trace,Flow.VM.execution_iff,callback,Flow.Runs.read_iff] at run
  obtain ⟨_,_,ok⟩ := Flow.Linear.fetch_runs.mp run
  unfold Flow.Linear.insist at ok
  split at ok
  · obtain ⟨_,_,last⟩ := Flow.Linear.fetch_runs.mp ok
    cases last
    rename_i done
    cases done
    exact ⟨rfl,rfl,rfl⟩
  · cases ok

end JsProof.Test262.NaNFlow
