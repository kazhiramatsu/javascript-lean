import FlowTypedArrayBrandArguments

/-!
Method entry stops where the original fragment stops. Unsupported
normal continuations are blocked. A bad comparator is rejected before
receiver validation and the factory checks constructibility first.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TypedArrayBrandComposition
open Objects Flow.Linear TypedArrayBrands
open DataViewFlow (Trace scriptPlan allocate buffer assignName)
variable {h t u : Store} {args more : List Atom} {actuals : List V} {v base : V}
  {r : Ref} {kind : Dispatch} {probe : Probe} {event : Observation}
  {s : Statement} {out : Option Observation} {xs ys p : TypedArrayBrands.Program}
  {es : List Observation} {strict : Bool}


def method (receiver : V) (args : List V) (route : Route) : Code Store Observation :=
  .read fun h =>
    match route with
    | .from => fetch (factory h receiver (emptySource h args)) .done
    | .of => fetch (factory h receiver true) .done
    | .identity => .done (.returned receiver)
    | .validate => fetch (checkReceiver h receiver) .done
    | .slot => fetch (checkSlot h receiver) .done
    | .comparator =>
      if comparatorOK h args then fetch (checkReceiver h receiver) .done else .done (.fail .comparator)
    | .buffer => .done (inspect h receiver fun w => .object w.view.buffer)
    | .length => .done (inspect h receiver fun w => number (w.length.getD 0))
    | .byteLength => .done (inspect h receiver fun w => number w.byteLength)
    | .byteOffset => .done (inspect h receiver fun w => number w.byteOffset)
    | .tag => .done (tag h receiver)
    | .generic => .blocked "unsupported typed array body"

theorem method_eq (receiver : V) (args : List V) (route : Route) (h : Store) :
    effect (method receiver args route) h = do
      let result ← enter h receiver args route
      return (result,h) := by
  rw [method,effect]
  cases route with
  | comparator =>
    dsimp only [enter]
    split
    · cases checkReceiver h receiver <;> rfl
    · rfl
  | «from» | «of» | validate | slot =>
    dsimp only [enter]
    rw [Flow.Linear.lookup]
    apply continue_eq
    intro
    rfl
  | _ => rfl

theorem method_iff {route : Route} :
    Trace (method v actuals route) h event t ↔ enter h v actuals route = some event ∧ t = h := by
  rw [Trace,trace_iff,method_eq]
  constructor
  · intro ok
    obtain ⟨_,found,ran⟩ := Assign.bind_some_iff.mp ok
    cases ran
    exact ⟨found,rfl⟩
  · rintro ⟨found,rfl⟩
    rw [found]
    rfl

theorem comparator_first (invalid : comparatorOK h actuals = false) :
    Trace (method v actuals .comparator) h (.fail .comparator) h := by
  apply method_iff.mpr
  exact ⟨by rw [enter,invalid]; rfl,rfl⟩

theorem unsupported (v : V) (args : List V) (h : Store) :
    effect (method v args .generic) h = none := rfl

end JsProof.Test262.TypedArrayBrandComposition
