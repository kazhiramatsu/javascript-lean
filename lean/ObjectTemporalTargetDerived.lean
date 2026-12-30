import ObjectTemporalTargetClass

/-!
The implicit derived constructor forwards its unchanged arguments to
the Temporal base with the derived function as newTarget. The new
object belongs to both constructors. Its internal slots survive both
membership checks.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.Target
open Values (Number Text)
open ConstructorRealm (protoKey)
variable {S : Type} {w t u : World S} {v : Payload} {base parentId c p i : ObjectId}

def normalOps : ConstructorRealm.Ops S := ⟨plain,fun _ => none,1⟩

structure Derived (w : World S) (base parentId fnProto : ObjectId) (v : Payload)
    (c p i : ObjectId) (u t : World S) : Prop where
  chosen : ClassDefinition.select (inherit base fnProto) w.heap (.object base) =
    some (.normal ⟨base,some parentId⟩,w.heap)
  installed : Class w base parentId c p u
  forwarded : Created normalOps (fun _ => parentId) u c p v i t
  prototype : parent t.heap i = some (.normal (some p),t.heap)
  property : Get plain t.heap c protoKey (.object c) 1 (.normal (.object p),t.heap)
  ownClass : Instance t.heap c i
  parentClass : Instance t.heap base i
  payload : t.internal i = some v
  preserves : w.extendsHeap t

theorem derived (fnProto : ObjectId) (slot : BaseSlot w base parentId)
    {o} (live : w.heap.node parentId = some o) (valid : v.valid = true) :
    ∃ c p i u t, Derived w base parentId fnProto v c p i u t := by
  obtain ⟨c,p,u,grown⟩ := grow_class base w live
  obtain ⟨i,t,made⟩ := created (ops := normalOps) (w := u) (fun _ => parentId)
    grown.slot.read valid
  have ut := made.slot.2.2.2.2.2.2
  have wt := World.append grown.original ut
  have read := (grown.slot.kept ut).read
  have first : parent t.heap i = some (.normal (some p),t.heap) :=
    parentOf made.slot.2.2.1 rfl
  have next : parent t.heap p = some (.normal (some parentId),t.heap) :=
    parentOf (ut.2 _ _ grown.proto).1 rfl
  exact ⟨c,p,i,u,t,selected fnProto slot.read,grown,made,first,read,
    instance_of read (.found first),
    instance_of (slot.kept wt).read (.link first grown.distinct (.found next)),
    made.slot.2.2.2.1,wt⟩

end JsProof.Objects.Temporal.Target
