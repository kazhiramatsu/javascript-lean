import FlowClassOrdinaryGet
import FlowClassOrdinaryBuild
import ObjectSuperReference

/-! Super references preserve the original receiver through the entire
    operation. The key expression may change the home object's prototype
    before it is read, and converting the key can change the lookup heap. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.OrdinarySuper
open Objects (Heap ObjectId)
open Objects.Compound.Property (Hooks Expression)
open Objects.SuperRef (Pending Location)
open OrdinaryAccess (Dispatcher Dispatches)
open ObjectEffect (Code lift next atomic chain)
open Effect (Implements)

variable {S Q R : Type} {sys : System (Heap S) Q R}

def base (home : ObjectId) (index : Code S Q R Objects.Value) : Code S Q R (Objects.Value × Objects.Value) :=
  next index fun k =>
    .read fun h =>
      (OrdinaryAccess.fetch (h.node home)).bind fun o =>
        .done (.normal (Objects.Prototypes.encode o.prototype,k))

def resolve (home : ObjectId) (receiver index : Code S Q R Objects.Value) : Code S Q R Pending :=
  next receiver fun self =>
  next (base home index) fun raw =>
    .done (.normal ⟨raw.1,raw.2,self⟩)

variable {recv idx : Code S Q R Objects.Value} {receiver index : Expression S}

theorem base_iff (home : ObjectId) (keyed : Implements sys idx index) :
    Implements sys (base home idx) (Objects.Assignment.Super.resolve home index) := by
  unfold base Objects.Assignment.Super.resolve
  apply chain keyed
  intro k s out u
  rw [Runs.read_iff,Runs.bind_iff]
  dsimp only
  cases s.node home with
  | none =>
    constructor
    · rintro ⟨_,_,missing,_⟩; cases missing
    · intro bad; cases bad
  | some obj =>
    constructor
    · rintro ⟨_,_,found,last⟩
      cases found
      cases last
      rfl
    · intro eq
      cases eq
      exact ⟨_,_,.done ..,.done ..⟩

theorem resolve_iff (home : ObjectId) (got : Implements sys recv receiver)
    (keyed : Implements sys idx index) :
    Implements sys (resolve home recv idx) (Objects.SuperRef.resolve home receiver index) := by
  unfold resolve Objects.SuperRef.resolve
  apply chain got
  intro self
  apply chain (base_iff home keyed)
  intro raw
  exact Implements.done _

def readAt (ops : Hooks S) (fire : Dispatcher S Q R) (ref : Pending) :
    Code S Q R (Location × Objects.Value) :=
  next (lift (fun h => Objects.Lineage.coerce ops.realm h ref.base)) fun obj =>
  next (lift (fun h => Objects.Compound.Property.key ops h ref.name)) fun k =>
  .read fun h =>
    next (OrdinaryAccess.get fire obj k ref.receiver h.nodes.length) fun v =>
      .done (.normal (⟨ref.base,k,ref.receiver⟩,v))

variable {ops : Hooks S} {fire : Dispatcher S Q R}

theorem read_iff (ok : Dispatches sys fire ops.calls) (ref : Pending) :
    Implements sys (readAt ops fire ref) (fun h => Objects.SuperRef.read ops h ref) := by
  unfold readAt Objects.SuperRef.read
  apply chain (atomic _)
  intro obj
  apply chain (atomic _)
  intro k s out u
  rw [Runs.read_iff]
  exact chain (OrdinaryAccess.get_iff ok obj k ref.receiver s.nodes.length)
    (fun v => Implements.done _)

def call (ops : Hooks S) (fire : Dispatcher S Q R) (home : ObjectId)
    (receiver index : Code S Q R Objects.Value) (invoke : Objects.Value → Objects.Value → Code S Q R Objects.Value) :
    Code S Q R Objects.Value :=
  next (resolve home receiver index) fun ref =>
  next (readAt ops fire ref) fun pair =>
    invoke pair.2 pair.1.receiver

theorem call_iff (home : ObjectId) (ok : Dispatches sys fire ops.calls)
    (got : Implements sys recv receiver) (keyed : Implements sys idx index)
    {run : Objects.Value → Objects.Value → Code S Q R Objects.Value}
    {invoke : Heap S → Objects.Value → Objects.Value → Option (Objects.Outcome S Objects.Value)}
    (calls : ∀ fn self, Implements sys (run fn self) (fun h => invoke h fn self)) :
    Implements sys (call ops fire home recv idx run)
      (Objects.SuperRef.call ops home receiver index invoke) := by
  unfold call Objects.SuperRef.call
  apply chain (resolve_iff home got keyed)
  intro ref
  apply chain (read_iff ok ref)
  exact fun _ => calls _ _

end JsProof.Flow.OrdinarySuper
