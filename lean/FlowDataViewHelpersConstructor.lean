import FlowDataViewHelpersMake
import FlowClassOrdinaryGet

/-!
The constructor helper reads a prototype from its one-node projected
heap, then demonstrates the actual fresh allocation for any caller heap.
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


def fire (observer : Calls Unit) : Flow.OrdinaryAccess.Dispatcher Unit Empty Empty :=
  fun fn receiver args =>
    .read fun heap =>
      let out := observer fn receiver args heap
      .write out.2 (.done out.1)

theorem dispatches (observer : Calls Unit) :
    Flow.OrdinaryAccess.Dispatches machine (fire observer) observer := by
  intro fn receiver args start out after
  rw [runs_iff]; exact Iff.rfl

def prototype (observer : Calls Unit) :=
  Flow.OrdinaryAccess.get (fire observer) 0 prototypeKey (.object 0) 1

theorem prototype_iff :
    Trace (prototype observer) probeHeap (.normal (.object DataViewDirect.prototype)) probeHeap ↔
    Get observer probeHeap 0 prototypeKey (.object 0) 1
      (.normal (.object DataViewDirect.prototype),probeHeap) :=
  Flow.VM.execution_iff.trans
    ((Flow.OrdinaryAccess.get_iff (dispatches observer) ..).trans get_iff.symm)

def allocate : Code (Heap Unit) ObjectId :=
  .read fun heap =>
    let created := heap.allocate DataViewDirect.viewObject
    .write created.2 (.done created.1)

theorem allocation (h : Heap Unit) :
    let a := h.allocate DataViewDirect.viewObject
    Trace allocate h a.1 a.2 := by
  exact trace_iff.mpr rfl

def Checked :=
  DataViewDirect.initialStore.callable (.object DataViewDirect.constructor) = true ∧
  Constructors.Constructible .ordinary ∧
  DataViewDirect.initialStore.constructible (.object DataViewDirect.constructor) = true ∧
  (∀ call : Calls Unit,
    Trace (prototype call) probeHeap (.normal (.object DataViewDirect.prototype)) probeHeap) ∧
  ∀ h : Heap Unit, ∃ i post, Trace allocate h i post ∧
      h.node i = none ∧ post.node i = some DataViewDirect.viewObject

theorem checked_iff : Checked ↔ Probed := by
  constructor
  · rintro ⟨fn,target,ok,read,allocated⟩
    refine ⟨fn,target,ok,fun call => prototype_iff.mp (read call),?_⟩
    intro h
    obtain ⟨i,post,done,fresh,stored⟩ := allocated h
    have eq := Option.some.inj ((trace_iff.mp (allocation h)).symm.trans (trace_iff.mp done))
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact ⟨fresh,stored⟩
  · intro ok
    exact ⟨ok.function,ok.targetOK,ok.newTarget,fun call => prototype_iff.mpr (ok.read call),
      fun h => ⟨_,_,allocation h,ok.allocated h⟩⟩

end JsProof.Test262.DataViewHelpersComposition
