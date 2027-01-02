import FlowDataViewDirectCall
import FlowLinearChange
import Test262DataViewHelpers

/-!
The helper group uses the same request resolution and view construction
as the direct scripts. A conversion callback on a detached buffer still
runs before the byte-length witness is examined.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.DataViewHelpersComposition
open Objects Objects.DataViews DataViewHelpers Flow.Linear
open DataViewFlow (Trace)
open DataViewDirectComposition (arguments arguments_iff counted converted reserve reserved)
open DataViewBytesComposition (index)
variable {p : DataViewHelpers.Program} {s : Setup} {r : DataViewHelpers.Result} {c : Counter} {q : Shape}
    {a b : Object} {h post : Heap Unit} {observer : Calls Unit} {helper : Helper} {strict : Bool}


def construct (args : DataViewDirect.Operands) :=
  DataViewCreation.initializeView (args.input true) (index args.offset)
    (args.count.map index) reserve

theorem construct_iff {args : DataViewDirect.Operands} {out : Except Construction.Fault Construction.View}
    {after : DataViewRange.State} :
    Trace (construct args) args.scope out after ↔
    Construction.Constructs (args.input true) DataViewDirect.fresh args.scope (out,after) :=
  DataViewCreation.constructs (converted args.offset) (counted args true) reserved

def CreatedBy (s : Setup) (r : DataViewHelpers.Result) :=
  Trace (arguments s.request) DataViewDirect.initial r.args
    {DataViewDirect.initial with scope := r.args.scope} ∧
  Trace (construct r.args) r.args.scope (.ok r.value) r.after

theorem created_iff : CreatedBy s r ↔ Created s r := by
  rw [CreatedBy,arguments_iff,construct_iff]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,rfl⟩,h.2⟩⟩

theorem backing (ok : CreatedBy s r) :
    let h := DataViewDirect.commit r.after r.value
    DataViews.get (DataViewTable.slots h.heap) h.observe (.object r.value.created.object) .buffer =
      .ok r.args.object ∧ r.value.created.prototype = DataViewDirect.prototype :=
  (created_iff.mp ok).backing

def detach : Code DataViewRange.State Unit := update (fun state => state.detach bufferId)

structure Count (c : Counter) : Prop where
  small : c.small
  removed : Trace detach c.before () c.removed
  executed : Trace (construct c.args) c.removed (.error .detachedBefore) c.after
  called : c.after.invoked = [(methodId,DataViewRange.Hook.valueOf)]
  exception : c.error.accepts c.after .detachedBefore = true
  observed : Values.Number.ofNat (c.first+c.add) = Values.Number.ofNat c.expected

theorem count_iff : Count c ↔ Counted c := by
  constructor
  · intro h
    exact ⟨h.small,(update_trace (f := fun state : DataViewRange.State => state.detach bufferId)).mp h.removed,(construct_iff (args := c.args)).mp h.executed,
      h.called,h.exception,h.observed⟩
  · intro h
    exact ⟨h.small,(update_trace (f := fun state : DataViewRange.State => state.detach bufferId)).mpr h.removed,(construct_iff (args := c.args)).mpr h.executed,
      h.called,h.exception,h.observed⟩

theorem reached (ok : Count c) :
    Trace (detach.bind fun _ => construct c.args) c.before (.error .detachedBefore) c.after := by
  rw [Trace,trace_iff,resume,store_trace.mp ok.removed]
  exact trace_iff.mp ok.executed

end JsProof.Test262.DataViewHelpersComposition
