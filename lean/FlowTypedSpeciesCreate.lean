import FlowTypedSpeciesSelect
import ObjectTypedSpecies

/-! Execute the chosen constructor in the heap delivered by the last
getter. The slots and the buffer witness are read after construction.
Only then are the requested size and Number/BigInt family checked. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Flow.TypedSpecies
open Objects TypedArrays
open Objects.TypedArrays.Species (Ops Arguments Produced Created)
open ObjectEffect (Code next)
open Effect (Implements)
open OrdinaryAccess (Dispatcher Dispatches)

abbrev Builder (S Q R : Type) := ObjectId → Arguments → Code S Q R Objects.Value

variable {S Q R : Type} {sys : System (Heap S) Q R} {fire : Dispatcher S Q R}
  {ops : Ops S} {build : Builder S Q R}

def ImplementsBuilder (sys : System (Heap S) Q R) (ops : Ops S) (build : Builder S Q R) :=
  ∀ id args, Implements sys (build id args) (ops.construct id args)

def finish (ops : Ops S) (kind : Element) (args : Arguments) (v : Objects.Value) :
    Code S Q R Witness := .read fun h =>
  match validate (ops.slots h) (ops.load h) v with
  | .normal w => .done (Species.check kind args w)
  | .typeError => .done .typeError
  | .throwValue x => .done (.throwValue x)

theorem finish_iff (ops : Ops S) (kind : Element) (args : Arguments) (v : Objects.Value) :
    Implements sys (finish ops kind args v) (fun h => some (Species.finish ops kind args v h,h)) := by
  intro h result t
  dsimp only
  rw [finish,Runs.read_iff,Species.finish,Option.some.injEq,Prod.mk.injEq]
  cases validate (ops.slots h) (ops.load h) v <;> exact Runs.done_iff

def create (ops : Ops S) (build : Builder S Q R) (k : Element) (args : Arguments)
    (id : ObjectId) : Code S Q R Witness :=
  next (build id args) (finish ops k args)

theorem create_iff (made : ImplementsBuilder sys ops build) (k : Element) (args : Arguments)
    (id : ObjectId) : Implements sys (create ops build k args id) (Species.create ops k args id) :=
  ObjectEffect.chain (made id args) (finish_iff ops k args)

def produce (ops : Ops S) (fire : Dispatcher S Q R) (build : Builder S Q R)
    (w : Witness) (args : Arguments) : Code S Q R Witness :=
  next (SpeciesSelection.select ops.select fire w.id) (create ops build w.view.element args)

theorem produce_iff (valid : Dispatches sys fire ops.select.getter)
    (made : ImplementsBuilder sys ops build) (w : Witness) (args : Arguments) :
    Implements sys (produce ops fire build w args) (Species.run ops w args) :=
  ObjectEffect.chain (SpeciesSelection.select_iff valid w.id)
    (create_iff made w.view.element args)

theorem produced {e : Expansion (Heap S) Q R}
    (valid : Dispatches (plain e) fire ops.select.getter)
    (made : ImplementsBuilder (plain e) ops build) {w args h out t} :
    VM.Trace e (VM.start (produce ops fire build w args) h) (VM.start (.done out) t) ↔
    Produced ops w args h (out,t) := by
  rw [VM.execution_iff,produce_iff valid made,Species.run_iff]

end JsProof.Flow.TypedSpecies
