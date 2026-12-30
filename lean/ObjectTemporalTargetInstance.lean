import ObjectTemporalTargetCreate
import ObjectHasInstanceWalk
import ObjectClassConstructor

/-!
Resolve class heritage using the ordinary constructor gate. To prove
instanceof, read the actual constructor property, walk concrete prototype
links, and supply a sufficient depth to the ordinary HasInstance algorithm.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.Target
open Values (Number Text)

open ConstructorRealm (protoKey)
open ClassDefinition (Callable)
variable {S : Type} {h : Heap S} {ctor proto id : ObjectId}

def plain : Calls S := fun _ _ _ heap => (.typeError,heap)

def readProto (heap : Heap S) (i : ObjectId) :=
  get plain heap i protoKey (.object i) 1

def parent : HasInstance.Read S := fun heap i => do
  let o ← heap.node i
  return (.normal o.prototype,heap)

def inherit (id fnProto : ObjectId) :=
  Callable.ordinary.ops (S := S) id fnProto readProto

theorem selected (fnProto : ObjectId)
    (read : Get plain h ctor protoKey (.object ctor) 1 (.normal (.object proto),h)) :
    ClassDefinition.select (inherit ctor fnProto) h (.object ctor) =
      some (.normal ⟨ctor,some proto⟩,h) := by
  have allowed := (ClassDefinition.gate_exact (f := .ordinary) ctor fnProto
    (S := S) readProto).mpr .ordinary
  exact ClassDefinition.through_get (ops := inherit ctor fnProto) (v := .object proto)
    allowed (get_iff.mp read)

theorem parentOf {o : Object} (node : h.node id = some o) (link : o.prototype = some proto) :
    parent h id = some (.normal (some proto),h) := by
  rw [parent,node]
  change some (Objects.Completion.normal o.prototype,h) = _
  rw [link]

def ops (fn fuel : Nat) : HasInstance.Ops S :=
  ⟨fun _ k => decide (k = fn),fun _ _ => none,fun _ _ _ => none,readProto,
    fun heap i p => HasInstance.follow parent p fuel heap i⟩

def Instance (heap : Heap S) (fn instanceId : ObjectId) :=
  ∃ depth, HasInstance.run (ops fn depth) heap (.object fn) (.object instanceId) =
    some (.normal true,heap)

theorem instance_of
    (read : Get plain h ctor protoKey (.object ctor) 1 (.normal (.object proto),h))
    (hit : HasInstance.Visited parent proto h id (.normal true,h)) : Instance h ctor id := by
  obtain ⟨n,walk⟩ := HasInstance.follow_iff.mpr hit
  have choose : HasInstance.route (ops ctor n) h (.object ctor) (.object id) = .inspect ctor id := by
    change (if decide (ctor = ctor) then HasInstance.Route.inspect ctor id else .stop) = _
    rw [decide_eq_true rfl]
    rfl
  refine ⟨n,HasInstance.run_iff.mpr ?_⟩
  rw [HasInstance.ResultOf,choose]
  exact ⟨_,get_iff.mp read,.walked walk⟩

end JsProof.Objects.Temporal.Target
