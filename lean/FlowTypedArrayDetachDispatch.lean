import FlowTypedArrayDetachEntry

/-!
A method lookup returns a concrete entry before the dispatch. Only
an intact typed-array slot with an out-of-bounds witness can proceed
to the specialized subarray continuation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TypedArrayDetachComposition
open Objects TypedArrays Flow.Linear TypedArrayBrands TypedArrayFamily TypedArrayStates TypedArrayDetach
open TypedArrayInstances (Getter)
open DataViewFlow (Trace)
open TypedArrayFactoryComposition (build build_iff followed required detachView release)
variable {l : Layout} {name : String} {args : Arguments} {why : Reason}
  {fb : Calls Unit} {route : Route} {probe : TypedArrayDetach.Probe}
  {e : Element} {f : Factory} {pr : TypedArrayDetach.Program} {strict : Bool}


def chooseRoute (fb : Calls Unit) (l : Layout) (name : String) (args : Arguments) :
    Route → Code Unit Reason
  | .validate => entry l args.values .validate
  | .comparator => entry l args.values .comparator
  | .generic => Flow.Linear.require (name = "toString") (delegate fb l)
  | .slot =>
    Flow.Linear.require (name = "subarray") <|
    Flow.Linear.require ((checkSlot (l.store .detached) target).isNone = true) <|
    Flow.Linear.require ((l.record .detached).outOfBounds = true) <|
      match args with
      | .flagged x y => .done (.species x y)
      | _ => .blocked "missing conversion sites"
  | _ => .blocked "unsupported typed method"

theorem route_eq (fb : Calls Unit) (l : Layout) (name : String) (args : Arguments) (r : Route) :
    effect (chooseRoute fb l name args r) () =
      (attempt name args r).map (fun x => (x,())) := by
  cases r with
  | validate => exact bounds _ _
  | comparator =>
    rw [chooseRoute,compare,attempt]
    cases args.validComparator <;> rfl
  | «generic» =>
    rw [chooseRoute,Flow.Linear.require,attempt]
    split
    · exact delegate_eq _ _
    · rfl
  | slot =>
    unfold chooseRoute attempt
    rw [Flow.Linear.require]
    by_cases called : name = "subarray"
    · rw [ite_eq_left called,ite_eq_left called]
      have has : (checkSlot (l.store .detached) target).isNone = true := rfl
      have bad : (l.record .detached).outOfBounds = true := rfl
      rw [Flow.Linear.require,ite_eq_left has,Flow.Linear.require,ite_eq_left bad]
      cases args <;> rfl
    · rw [ite_eq_right called,ite_eq_right called];rfl
  | _ => rfl

def invoke (fb : Calls Unit) (l : Layout) (name : String) (args : Arguments) :
    Code Unit Reason :=
  (lookupMember fb l name).bind fun method => chooseRoute fb l name args method.route

theorem invoke_iff (align : l.offset % l.kind.bytes = 0) :
    Trace (invoke fb l name args) () why () ↔ Invoked l name args why := by
  rw [Trace,Flow.VM.execution_iff,invoke,Flow.Runs.bind_iff,← result_iff align,
    result,Assign.bind_some_iff]
  constructor
  · rintro ⟨method,⟨⟩,got,called⟩
    refine ⟨method,resolves.mp (Flow.VM.execution_iff.mpr got),?_⟩
    rw [runs_iff,route_eq] at called
    cases eq : attempt name args method.route with
    | none => rw [eq] at called; cases called
    | some r => rw [eq] at called; cases called; rfl
  · rintro ⟨method,got,called⟩
    refine ⟨method,(),Flow.VM.execution_iff.mp (resolves.mpr got),?_⟩
    rw [runs_iff,route_eq,called]
    rfl

end JsProof.Test262.TypedArrayDetachComposition
