import FlowTypedArrayDetachEffects

/-!
Use the same method-entry machine as the brand profiles. Invalid
comparators take precedence over bounds. The generic toString case
performs a fresh join lookup on the same receiver.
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


open TypedArrayBrandComposition (method method_eq)

def entry (l : Layout) (values : List V) (route : Route) : Code Unit Reason :=
  (isolate (l.store .detached) (method target values route)).bind fun result =>
    match result.1 with
    | .fail .comparator => .done .comparator
    | .fail .bounds => .done .bounds
    | _ => .blocked "unexpected method completion"

theorem bounds (l : Layout) (values : List V) :
    effect (entry l values .validate) () = some (.bounds,()) := by
  rw [entry,Flow.Linear.sequence,isolate_eq,method_eq,validate_first (detached _)]
  rfl

theorem compare (l : Layout) (a : Arguments) :
    effect (entry l a.values .comparator) () =
    if a.validComparator then some (.bounds,()) else some (.comparator,()) := by
  rw [entry,Flow.Linear.sequence,isolate_eq,method_eq]
  have h := comparator l .detached a
  cases yes : a.validComparator with
  | true => rw [sort_first (detached _) (h.trans yes)]; rfl
  | false => rw [enter,h.trans yes]; rfl

def delegate (fb : Calls Unit) (l : Layout) : Code Unit Reason :=
  (lookupMember fb l "join").bind fun join =>
    Flow.Linear.require ((l.store .detached).callable (.object join.id) = true) <|
      (entry l [] join.route).bind fun raised =>
        Flow.Linear.require (raised = .bounds) (.done .join)

theorem delegate_eq (fb : Calls Unit) (l : Layout) :
    effect (delegate fb l) () = some (.join,()) := by
  have join : resolve .prototype "join" =
      some (⟨16,.prototype,"join",1,.validate⟩ : Entry) := rfl
  have ok := (method_flags (l.store .detached) join).1
  rw [delegate,Flow.Linear.sequence,lookup_eq,join]
  dsimp only [Option.map,Bind.bind,Option.bind]
  rw [Flow.Linear.require,ite_eq_left ok,Flow.Linear.sequence,bounds]
  dsimp only [Bind.bind,Option.bind]
  rw [Flow.Linear.require,ite_eq_left rfl]
  rfl

end JsProof.Test262.TypedArrayDetachComposition
