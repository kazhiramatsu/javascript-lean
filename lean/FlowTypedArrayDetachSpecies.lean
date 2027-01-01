import FlowTypedArrayDetachLookup

/-!
A detached subarray still converts start and end in order. It reads
constructor and @@species with different receivers before species
construction fails. The saved byte offset is used on that last step.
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


def speciesCtor (fb : Calls Unit) (l : Layout) : Code Unit V :=
  (readAt fb l.kind .prototype (.named "constructor") target 1).bind fun original =>
  (readAt (TypedArrayInstances.dispatch (l.store .detached) fb)
    l.kind .constructor .species original 2).bind fun selected =>
    Flow.Linear.require ((Node.concrete l.kind).constructible = true) (.done selected)

theorem species_eq (fb : Calls Unit) (l : Layout) :
    effect (speciesCtor fb l) () = some (ctor l.kind,()) := by
  obtain ⟨own,identity,valid⟩ := species l
  rw [speciesCtor,Flow.Linear.sequence,found (own fb)]
  dsimp only [Bind.bind,Option.bind]
  rw [Flow.Linear.sequence,found (identity fb)]
  dsimp only [Bind.bind,Option.bind]
  rw [Flow.Linear.require,ite_eq_left valid]
  rfl

def construct (l : Layout) (buffer offset count : Nat) : Code Unit ErrorName :=
  Flow.Linear.require (buffer = bufferId) <|
  if offset % l.kind.bytes ≠ 0 then .done .rangeError
  else if count > 9007199254740991 then .done .rangeError
  else match (l.store .detached).load buffer with
    | .detached => .done .typeError
    | .live _ => .blocked "no failure in region initialization"

theorem construct_eq (l : Layout) (offset count : Nat) :
    effect (construct l bufferId offset count) () =
      (initializeRegion l offset count).map (fun e => (e,())) := by
  rw [construct,Flow.Linear.require,ite_eq_left rfl,initializeRegion]
  split
  · rfl
  · split <;> rfl

abbrev Marks := Bool × Bool

def event (fb : Calls Unit) (l : Layout) : Action → Code Marks Unit
  | .convert id value => .read fun s => .write (update s (.convert id value)) (.done ())
  | .select id =>
    (isolate () (speciesCtor fb l)).bind fun chosen =>
      Flow.Linear.require (chosen.1 = .object id) (.done ())
  | .construct id off size =>
    (isolate () (construct l id off size)).bind fun outcome =>
      Flow.Linear.require (outcome.1 = .typeError) (.done ())

theorem selected (fb : Calls Unit) (l : Layout) (s : Marks) :
    effect (event fb l (.select (address .constructor l.kind))) s = some ((),s) := by
  rw [event,Flow.Linear.sequence,isolate_eq,species_eq]
  dsimp only [Option.map,Bind.bind,Option.bind]
  rw [Flow.Linear.require,ctor,ite_eq_left rfl]
  rfl

theorem constructed (fb : Calls Unit) (ok : l.offset % l.kind.bytes = 0) (s : Marks) :
    effect (event fb l (.construct bufferId l.offset 0)) s = some ((),s) := by
  rw [event,Flow.Linear.sequence,isolate_eq,construct_eq,construction l ok]
  dsimp only [Option.map,Bind.bind,Option.bind]
  rw [Flow.Linear.require,ite_eq_left rfl]
  rfl

end JsProof.Test262.TypedArrayDetachComposition
