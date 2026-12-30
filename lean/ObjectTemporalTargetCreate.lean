import ObjectTemporalPayload
import ObjectConstructorRealm

/-!
Temporal constructors use the actual newTarget for prototype selection.
The continuation that installs internal slots is entered only after a
normal read. An abrupt getter keeps the exact raised value and heap and
prevents creation regardless of the fallback prototype.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.Target
open Values (Number Text)

open ConstructorRealm (Ops Default instanceObject protoKey)
variable {S : Type} {ops : Ops S} {df : Default} {w t : World S}
  {v : Payload} {n p i : ObjectId} {h : Heap S} {e : Value}

/-- Project the heap out of the slot-bearing constructor result. -/
def construct (op : Ops S) (fallback : Default) (start : World S)
    (newTarget : ObjectId) (payload : Payload) : Option (Outcome S ObjectId) :=
  Outcome.after (ConstructorRealm.read op newTarget fallback start.heap) fun proto state => do
    let (k,u) ← ({start with heap := state} : World S).create (fun _ => proto) payload
    return (.normal k,u.heap)

theorem propagated
    (get : Get ops.calls w.heap n protoKey (.object n) ops.fuel (.throwValue e,h)) :
    construct ops df w n v = some (.throwValue e,h) := by
  rw [construct,ConstructorRealm.failed get]
  rfl

theorem no_instance
    (get : Get ops.calls w.heap n protoKey (.object n) ops.fuel (.throwValue e,h)) :
    ∀ j a, construct ops df w n v ≠ some (.normal j,a) := by
  intro j a hit
  rw [propagated get] at hit
  cases hit

structure Created (op : Ops S) (fallback : Default) (start : World S)
    (target proto : ObjectId) (payload : Payload) (id : ObjectId) (finish : World S) : Prop where
  chosen : ConstructorRealm.Read op target fallback start.heap (.normal proto,start.heap)
  slot : start.Created (fun _ => proto) payload id finish
  ran : construct op fallback start target payload = some (.normal id,finish.heap)

theorem created (df : Default)
    (get : Get ops.calls w.heap n protoKey (.object n) ops.fuel (.normal (.object p),w.heap))
    (valid : v.valid = true) : ∃ i t, Created ops df w n p v i t := by
  obtain ⟨k,u,ok,state⟩ := World.created w (fun _ => p) valid
  have read := ConstructorRealm.own_object (fallback := df) get
  refine ⟨k,u,ConstructorRealm.read_iff.mp read,state,?_⟩
  rw [construct,read]
  change (do
    let (j,z) ← w.create (fun _ => p) v
    pure (Objects.Completion.normal j,z.heap)) = _
  rw [ok]
  rfl

end JsProof.Objects.Temporal.Target
