import FlowClassOrdinarySuper
import FlowClassOrdinarySet
import ObjectAssignmentProperty

/-! Super reads and ordinary writes share the same accessor dispatcher.
    Neither lookup nor the eventual write changes the receiver. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.OrdinaryReference
open Objects (Heap ObjectId)
open Objects.Compound.Property (Hooks Expression Raw)
open OrdinaryAccess (Dispatcher Dispatches)
open ObjectEffect (Code lift next atomic chain)
open Effect (Implements)

variable {S Q R : Type} {sys : System (Heap S) Q R}
  {ops : Hooks S} {fire : Dispatcher S Q R}

def evaluate (ops : Hooks S) (fire : Dispatcher S Q R) (home : ObjectId)
    (receiver index : Code S Q R Objects.Value) : Code S Q R Objects.Value :=
  next (OrdinarySuper.resolve home receiver index) fun ref =>
  next (OrdinarySuper.readAt ops fire ref) fun pair => .done (.normal pair.2)

theorem evaluate_iff (home : ObjectId) (ok : Dispatches sys fire ops.calls)
    {recv idx : Code S Q R Objects.Value} {receiver index : Expression S}
    (got : Implements sys recv receiver) (keyed : Implements sys idx index) :
    Implements sys (evaluate ops fire home recv idx)
      (Objects.SuperRef.evaluate ops home receiver index) := by
  unfold evaluate Objects.SuperRef.evaluate
  apply chain (OrdinarySuper.resolve_iff home got keyed)
  intro ref
  apply chain (OrdinarySuper.read_iff ok ref)
  exact fun _ => Implements.done _

def assign (ops : Hooks S) (fire : Dispatcher S Q R)
    (strict : Bool) (raw : Raw) (v : Objects.Value) : Code S Q R Unit :=
  next (lift (fun h => Objects.Lineage.coerce ops.realm h raw.1)) fun obj =>
  next (lift (fun h => Objects.Compound.Property.key ops h raw.2)) fun k =>
  .read fun h =>
    (OrdinaryAccess.set fire obj k v raw.1 h.nodes.length).bind fun result =>
      .read fun t =>
        let last := Objects.Compound.setResult strict (result,t)
        .write last.2 (.done last.1)

theorem assign_iff (ok : Dispatches sys fire ops.calls) (strict raw v) :
    Implements sys (assign ops fire strict raw v)
      (fun h => Objects.Assignment.Property.write ops strict h raw v) := by
  unfold assign Objects.Assignment.Property.write
  apply chain (atomic _)
  intro obj
  apply chain (atomic _)
  intro k h out t
  rw [Runs.read_iff]
  exact ObjectEffect.map (OrdinaryAccess.set_iff ok obj k v raw.1 h.nodes.length)
    (Objects.Compound.setResult strict)

end JsProof.Flow.OrdinaryReference
