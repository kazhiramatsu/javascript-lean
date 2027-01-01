import FlowClassOrdinaryReference
import FlowClassFieldCapture
import FlowObjectAssignment

/-! An ordinary computed reference keeps the uncoerced receiver. Its
    key can be converted by an effectful plan. A simple assignment
    evaluates its RHS before PutValue. The input and output heaps of
    all three expressions and either accessor are shared. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.OrdinaryReference
open Objects (Heap ObjectId Key)
open Objects.Compound.Property (Hooks Raw Expression Location)
open OrdinaryAccess (Dispatcher Dispatches)
open ObjectEffect (Code lift next atomic chain)
open Effect (Implements)

variable {S Q R : Type} {sys : System (Heap S) Q R}
  {ops : Hooks S} {fire : Dispatcher S Q R}
  {base index rhs : Expression S}
  {b i y : Code S Q R Objects.Value}
  {convert : Objects.Value → Code S Q R Key}

def resolve (b i : Code S Q R Objects.Value) : Code S Q R Raw :=
  next b fun object =>
  next i fun index => .done (.normal (object,index))

theorem resolve_iff (left : Implements sys b base) (right : Implements sys i index) :
    Implements sys (resolve b i) (Objects.Compound.Property.resolve base index) :=
  chain left fun _ => chain right fun _ => Implements.done _

def read (ops : Hooks S) (fire : Dispatcher S Q R)
    (convert : Objects.Value → Code S Q R Key) (raw : Raw) :
    Code S Q R (Location × Objects.Value) :=
  next (lift (fun h => Objects.Lineage.coerce ops.realm h raw.1)) fun obj =>
  next (convert raw.2) fun property =>
  .read fun s =>
    next (OrdinaryAccess.get fire obj property raw.1 s.nodes.length) fun v =>
      .done (.normal ((raw.1,property),v))

theorem read_iff (ok : Dispatches sys fire ops.calls)
    (keyed : FieldSchedule.Converts sys convert ops) (raw) :
    Implements sys (read ops fire convert raw)
      (fun h => Objects.Compound.Property.read ops h raw) := by
  unfold read Objects.Compound.Property.read
  apply chain (atomic _)
  intro obj
  apply chain (keyed _)
  intro k s out t
  rw [Runs.read_iff]
  exact chain (OrdinaryAccess.get_iff ok obj k raw.1 s.nodes.length)
    (fun _ => Implements.done _)

def set (ops : Hooks S) (fire : Dispatcher S Q R) (strict : Bool)
    (b i y : Code S Q R Objects.Value) : Code S Q R Objects.Value :=
  ObjectEffect.assign (resolve b i) (fun _ => none) (fun _ => y) (assign ops fire strict)

theorem set_iff (ok : Dispatches sys fire ops.calls)
    (left : Implements sys b base) (right : Implements sys i index)
    (value : Implements sys y rhs) (strict) :
    Implements sys (set ops fire strict b i y)
      (Objects.Assignment.run (Objects.Assignment.Property.actions ops strict base index rhs)) := by
  unfold set Objects.Assignment.run
  exact chain (resolve_iff left right) fun ref =>
    chain value fun v =>
    chain (assign_iff ok strict ref v) fun _ => Implements.done _

end JsProof.Flow.OrdinaryReference
