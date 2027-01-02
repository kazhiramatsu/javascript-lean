import FlowTypedSpeciesCreate
import FlowTypedImmutableAccess
import ObjectTypedImmutableCreate

/-! Execute the ordinary constructor selection and then invoke
the chosen constructor. Slot, protection and size observations
all happen in the heap returned by that invocation. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.TypedLockedSpecies
open Objects (Heap ObjectId)
open Objects.TypedArrays (Element Witness)
open Objects.TypedArrays.Species (Ops Arguments)
open Objects.TypedArrays.Immutable (Access)
open Objects.TypedArrays.Immutable.Create (Produced Locked)
open Linear (Code effect machine)
open Effect (Implements)
open TypedSpecies (Builder ImplementsBuilder)
open OrdinaryAccess (Dispatcher Dispatches)
variable {S : Type} {ops : Ops S} {build : Builder S Empty Empty}
  {fire : Dispatcher S Empty Empty} {lock : Locked S} {access : Access}
  {h t : Heap S} {w : Witness} {k : Element} {args : Arguments}

def finish (ops : Ops S) (lock : Locked S) (access : Access) (k : Element)
    (args : Arguments) (v : Objects.Value) : Code (Heap S) (Objects.Completion Witness) :=
  (TypedLocks.inspect ⟨ops.slots,ops.load,lock⟩ access v).bind fun
    | .valid w => .done (Objects.TypedArrays.Species.check k args w)
    | _ => .done .typeError

theorem finish_iff (ops : Ops S) (lock : Locked S) (access : Access) (k : Element)
    (args : Arguments) (v : Objects.Value) :
    Implements machine (finish ops lock access k args v)
      (fun h => some (Objects.TypedArrays.Immutable.Create.finish ops lock access k args v h,h)) := by
  intro h reply t
  dsimp only
  rw [Linear.runs_iff,finish,Linear.sequence,TypedLocks.inspect_effect,
    Objects.TypedArrays.Immutable.Create.finish]
  dsimp only [Option.bind_eq_bind,Option.bind]
  cases Objects.TypedArrays.Immutable.check (ops.slots h) (ops.load h) (lock h) access v <;> rfl

def create (ops : Ops S) (lock : Locked S) (access : Access) (build : Builder S Empty Empty)
    (k : Element) (args : Arguments) (id : ObjectId) :=
  ObjectEffect.next (build id args) (finish ops lock access k args)

theorem create_iff (made : ImplementsBuilder machine ops build)
    (lock : Locked S) (access : Access) (k : Element) (args : Arguments) (id : ObjectId) :
    Implements machine (create ops lock access build k args id)
      (Objects.TypedArrays.Immutable.Create.create ops lock access k args id) :=
  ObjectEffect.chain (made id args) (finish_iff ops lock access k args)

def produce (ops : Ops S) (fire : Dispatcher S Empty Empty) (lock : Locked S) (access : Access)
    (build : Builder S Empty Empty) (w : Witness) (args : Arguments) :=
  ObjectEffect.next (SpeciesSelection.select ops.select fire w.id)
    (create ops lock access build w.view.element args)

theorem produce_iff (valid : Dispatches machine fire ops.select.getter)
    (made : ImplementsBuilder machine ops build) (lock : Locked S) (access : Access)
    (w : Witness) (args : Arguments) :
    Implements machine (produce ops fire lock access build w args)
      (Objects.TypedArrays.Immutable.Create.run ops lock access w args) :=
  ObjectEffect.chain (SpeciesSelection.select_iff valid w.id)
    (create_iff made lock access w.view.element args)

theorem produced (valid : Dispatches machine fire ops.select.getter)
    (made : ImplementsBuilder machine ops build) {reply : Objects.Completion Witness} :
    VM.Trace Linear.expansion (VM.start (produce ops fire lock access build w args) h)
      (VM.start (.done reply) t) ↔ Produced ops lock access w args h (reply,t) := by
  rw [VM.execution_iff,produce_iff valid made,Objects.TypedArrays.Immutable.Create.run_iff]

end JsProof.Flow.TypedLockedSpecies
