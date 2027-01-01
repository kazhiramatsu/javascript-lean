import FlowDataViewReflectInput

/-!
The prototype is obtained after the initial bounds checks. Getter
effects precede allocation. A thrown getter bypasses allocation but
publishes the actual post-getter heap to the error handler.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.DataViewReflectComposition
open Objects Objects.DataViews Objects.DataViews.Construction Flow.Linear DataViewConstruct
open Flow.OrdinaryAccess (Dispatcher Dispatches)
open DataViewFlow (Trace)
variable {p : DataViewConstruct.Program} {h t : State} {resource strict host : Bool}
  {out : Except Fault Construction.View}


def make (x : Objects.Value) : DataViewFlow.Coerce State Created :=
  .read fun h =>
    let id := choose x
    let (obj,t) := h.allocate (parent id)
    .write t (.done (.ok ⟨obj,id⟩))

def allocateView (p : DataViewConstruct.Program) (resource : Bool) :
    DataViewFlow.Coerce State Created :=
  (query p resource target protoKey 1).bind fun
    | some (.normal x,h) => .write h (make x)
    | some (.throwValue v,h) => .write h (.done (.error (.thrown v)))
    | some (.typeError,h) => .write h (.done (.error .typeError))
    | none => .done (.error .typeError)

theorem allocation (p : DataViewConstruct.Program) (resource : Bool) :
    DataViewFlow.Converts (allocateView p resource) (create p resource) := by
  intro h
  rw [allocateView,Flow.Linear.sequence,query_eq,create,property]
  cases Objects.get (dispatch p resource) h target protoKey (.object target) 1 with
  | none => rfl
  | some pair =>
    obtain ⟨result,t⟩ := pair
    cases result <;> rfl

theorem throwing {v : Objects.Value}
    (thrown : Get (dispatch p resource) h target protoKey (.object target) 1 (.throwValue v,t)) :
    Trace (allocateView p resource) h (.error (.thrown v)) t := by
  rw [Trace,trace_iff,allocateView,Flow.Linear.sequence,query_eq,get_iff.mp thrown]
  rfl

def build (p : DataViewConstruct.Program) (resource : Bool) :
    Code State (Except Fault Construction.View) :=
  DataViewCreation.initializeView (input p resource) (coerceOffset p resource)
    (p.count.map number) (allocateView p resource)

theorem build_iff :
    Trace (build p resource) h out t ↔
    Constructs (input p resource) (create p resource) h (out,t) :=
  DataViewCreation.constructs (coerced p resource) (counted p resource) (allocation p resource)

theorem builds (p : DataViewConstruct.Program) (resource : Bool) :
    Trace (build p resource) p.heap (execute p resource).1 (execute p resource).2 :=
  build_iff.mpr (constructs_iff.mp rfl)

end JsProof.Test262.DataViewReflectComposition
