import FlowDataViewAlias
import Test262DataViewRange

/-!
An abrupt call retains the post-conversion state. In this profile a
ready byte operation must read fresh zero bytes. A successful setter
cannot be claimed as a range failure or as a zero-valued read.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.DataViewRangeComposition
open Objects Objects.DataViews Flow.Linear DataViewRange
open DataViewFlow (Trace scriptPlan)
open TypedArrayBrands (V)
variable {h t u : State} {s : Statement} {event : Event} {out : Option Event}
  {xs ys p : DataViewRange.Program} {es : List Event} {strict host : Bool}
  {probe : Probe} {ref : BufferRef} {obj : ObjectId}


def readFresh (a : Access) : Code State Event :=
  fetch (readZero zeros a) fun value => .done (.read a value)

theorem fresh_eq (a : Access) (h : State) : effect (readFresh a) h = emit h a := by
  rw [readFresh,emit,Flow.Linear.lookup]
  cases readZero zeros a <;> rfl

def observePlan : Probe → Code State Event
  | .call p => .read fun h =>
    fetch (p.plan h) fun args =>
      (DataViewFlow.access (DataViewTable.slots h.heap) p.op args).bind fun status =>
        match status with
        | .ok a => readFresh a
        | .error why => .done (.failed why)
  | .getter name key => (DataViewFlow.getter name key).bind fun result => .done (deliver key result)
  | .byte name i => (DataViewFlow.alias name i).bind readFresh

theorem observe_eq (p : Probe) (h : State) : effect (observePlan p) h = observe h p := by
  cases p with
  | call p =>
    rw [observePlan,effect,observe]
    apply lookup_eq
    intro args
    rw [Flow.Linear.sequence,DataViewFlow.access_eq]
    cases prepare (DataViewTable.slots h.heap) args.receiver p.op args.conversions h with
    | mk result last =>
      cases result with
      | error => rfl
      | ok a => exact fresh_eq a last
  | getter name key =>
    rw [observePlan,Flow.Linear.sequence,DataViewFlow.getter_eq,observe]
    cases h.metadata name key <;> rfl
  | byte name i =>
    rw [observePlan,Flow.Linear.sequence,DataViewFlow.alias_eq,observe]
    cases h.byte name i with
    | none => rfl
    | some a => exact fresh_eq a h

theorem observe_iff :
    Trace (observePlan probe) h event t ↔ Observed h probe event t := by
  rw [Trace,trace_iff,observe_eq,observed_iff]

theorem keeps_zero (ran : Trace (observePlan probe) h event t) : event.NoWrite :=
  (observe_iff.mp ran).no_write

end JsProof.Test262.DataViewRangeComposition
