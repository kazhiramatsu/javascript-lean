import FlowClassOrdinaryRead
import ObjectSuperStore

/-! Ordinary super stores. The lookup base comes from the home
    object, but an inherited setter receives the original receiver.
    A simple assignment converts its pending key after the RHS.
    A write through a previously read reference reuses the saved key. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.OrdinarySuper
open Objects (Heap ObjectId Key)
open Objects.Compound.Property (Hooks Expression)
open Objects.SuperRef (Pending Location)
open OrdinaryAccess (Dispatcher Dispatches)
open ObjectEffect (Code lift next atomic chain)
open Effect (Implements)

variable {S Q R : Type} {sys : System (Heap S) Q R}
    {ops : Hooks S} {fire : Dispatcher S Q R}
    {recv idx val : Code S Q R Objects.Value} {receiver index rhs : Expression S}

def set (fire : Dispatcher S Q R) (strict : Bool) (id : ObjectId)
    (k : Key) (self v : Objects.Value) : Code S Q R Unit :=
  .read fun h =>
  (OrdinaryAccess.set fire id k v self h.nodes.length).bind fun result =>
  .read fun t =>
    let last := Objects.Compound.setResult strict (result,t)
    .write last.2 (.done last.1)

theorem set_iff (ok : Dispatches sys fire ops.calls) (strict id k self v) :
    Implements sys (set fire strict id k self v)
      (fun h => Objects.SuperRef.set ops strict h id k self v) := by
  intro h out t
  rw [set,Runs.read_iff]
  exact ObjectEffect.map (OrdinaryAccess.set_iff ok id k v self h.nodes.length)
    (Objects.Compound.setResult strict)

def write (ops : Hooks S) (fire : Dispatcher S Q R) (strict : Bool) (ref : Location)
    (v : Objects.Value) : Code S Q R Unit :=
  next (lift (fun h => Objects.Lineage.coerce ops.realm h ref.base)) fun obj =>
    set fire strict obj ref.key ref.receiver v

theorem write_iff (ok : Dispatches sys fire ops.calls) (strict ref v) :
    Implements sys (write ops fire strict ref v)
      (fun h => Objects.SuperRef.write ops strict h ref v) := by
  unfold write Objects.SuperRef.write
  apply chain (atomic _)
  exact fun obj => set_iff ok strict obj ref.key ref.receiver v

def put (ops : Hooks S) (fire : Dispatcher S Q R) (strict : Bool) (ref : Pending)
    (v : Objects.Value) : Code S Q R Unit :=
  next (lift (fun h => Objects.Lineage.coerce ops.realm h ref.base)) fun obj =>
  next (FieldSchedule.key ops ref.name) fun k =>
    set fire strict obj k ref.receiver v

theorem put_iff (ok : Dispatches sys fire ops.calls) (strict ref v) :
    Implements sys (put ops fire strict ref v)
      (fun h => Objects.SuperRef.put ops strict h ref v) := by
  unfold put Objects.SuperRef.put
  apply chain (atomic _)
  intro obj
  apply chain (FieldSchedule.key_iff ops ref.name)
  exact fun k => set_iff ok strict obj k ref.receiver v

def assignment (ops : Hooks S) (fire : Dispatcher S Q R) (strict : Bool) (home : ObjectId)
    (recv idx val : Code S Q R Objects.Value) : Code S Q R Objects.Value :=
  ObjectEffect.assign (resolve home recv idx) (fun _ => none) (fun _ => val)
    (put ops fire strict)

theorem assignment_iff (ok : Dispatches sys fire ops.calls)
    (got : Implements sys recv receiver) (keyed : Implements sys idx index)
    (right : Implements sys val rhs) (strict home) :
    Implements sys (assignment ops fire strict home recv idx val)
      (Objects.Assignment.run (Objects.SuperRef.assignment ops strict home receiver index rhs)) := by
  unfold assignment Objects.Assignment.run
  exact chain (resolve_iff home got keyed) fun ref =>
    chain right fun v =>
    chain (put_iff ok strict ref v) fun _ => Implements.done _

end JsProof.Flow.OrdinarySuper
