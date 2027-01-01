import FlowDataViewBytesTransfer
import Test262DataViewByteBounds

/-!
A DataView call composes argument resolution, ordered preparation,
and transfer. A Uint8Array byte load reuses the same history. Metadata
and local reads cannot accidentally commit a byte change.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.DataViewBytesComposition
open Objects Objects.DataViews Flow.Linear DataViewBytes
open DataViewFlow (Trace scriptPlan)
open DataViewRange (State Hook)
variable {h t u : World} {s : State} {act : DataViewBytes.Action} {event : Event} {out : Option Event}
  {xs ys p : DataViewBytes.Program} {es pre post : List Event} {strict : Bool}
  {source : DataViewBytes.Source} {a : Access} {w : Update} {v : V}


def sample : DataViewBytes.Source → Code World Event
  | .apply c => .read fun h => fetch (c.plan h) fun args =>
      (enter (DataViewTable.slots h.scope.heap) c.op args).bind transfer
  | .byte name i => (inside (DataViewFlow.alias name i)).bind load
  | .metadata name key =>
      (inside (DataViewFlow.getter name key)).bind fun result =>
        match result with
        | .ok value => .done (.value value)
        | .error why => .done (.failed why)
  | .name name => .read fun h => fetch (h.scope.heap.lookup name) fun value => .done (.value value)

theorem sample_eq (source : DataViewBytes.Source) (h : World) :
    effect (sample source) h = access h source := by
  cases source with
  | apply c =>
    rw [sample,effect,access]
    apply lookup_eq
    intro args
    rw [Flow.Linear.sequence,enter_eq]
    cases prepare (DataViewTable.slots h.scope.heap) args.receiver c.op args.conversions h.scope with
    | mk result last => exact transfer_eq h last result
  | byte name i =>
    rw [sample,Flow.Linear.sequence,inside_eq,DataViewFlow.alias_eq,access]
    cases h.scope.byte name i with
    | none => rfl
    | some a => exact load_eq a h
  | metadata name key =>
    rw [sample,Flow.Linear.sequence,inside_eq,DataViewFlow.getter_eq,access]
    cases h.scope.metadata name key with
    | none => rfl
    | some result => cases result <;> rfl
  | name name =>
    rw [sample,effect,access]
    apply lookup_eq
    intro
    rfl

theorem sample_iff :
    Trace (sample source) h event t ↔ Observed h source event t := by
  rw [Trace,trace_iff,sample_eq,observed_iff]

theorem safe (run : Trace (sample source) h event t) :
    t.writes = event.commit h.writes ∧ event.Valid t.scope h.writes :=
  (sample_iff.mp run).effects

theorem failed {why : Failure} (run : Trace (sample source) h (.failed why) t) :
    t.writes = h.writes := (safe run).1

end JsProof.Test262.DataViewBytesComposition
