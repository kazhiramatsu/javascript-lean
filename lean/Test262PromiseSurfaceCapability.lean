import Test262PromiseSurfaceRealm

/-!
The published object contains a native promise and two distinct functions. Their object ids are fresh. The pair maps both function identities to a single capability in the shared PromiseMethod machine, including calls after publication.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.PromiseSurface
open Objects (ObjectId Object Descriptor Heap)
open GeneratorMeta (key objectProto)
open PromiseCallable (createPair)

structure Pending where
  promise : ObjectId
  functions : PromiseCallable.Pair
  cap : PromiseMethod.Pair
  tasks : PromiseMethod.World
  deriving Repr

def allocate (h : World) (s : PromiseMethod.World) : Pending :=
  let (p,t) := h.fresh .plain {prototype := some proto}
  let f := createPair t (.resolving false) (.resolving true)
  ⟨p,f,s.fresh,s.allocate⟩

def Pending.record (p : Pending) : Object :=
  {prototype := some objectProto,properties := [
    (key "promise",.fresh (.object p.promise)),
    (fieldName false,.fresh (.object p.functions.first)),
    (fieldName true,.fresh (.object p.functions.second))]}

def Pending.publish (p : Pending) :=
  p.functions.world.fresh .plain p.record

abbrev Memory := PromiseMethod.World

theorem separate (h : World) (s : Memory) :
    let p := allocate h s
    p.promise ≠ p.functions.first ∧ p.promise ≠ p.functions.second ∧
    p.functions.first ≠ p.functions.second ∧
    p.functions.world.helpers = h.helpers ∧
    p.tasks.tasks.lookup p.cap.dest = some (.pending []) := by
  let first := (h.fresh .plain {prototype := some proto}).2
  have distinct := PromiseCallable.two first (.resolving false) (.resolving true)
  have one := h.heap.node_allocate {prototype := some proto}
  have two := Heap.allocate_preserves one (PromiseCallable.layout (.resolving false))
  exact ⟨Nat.ne_of_lt (Heap.node_lt one),Nat.ne_of_lt (Heap.node_lt two),
    distinct.1,rfl,s.tasks.allocated⟩

theorem record_own (p : Pending) :
    p.publish.2.heap.node p.publish.1 = some p.record ∧
    p.record.own (key "promise") = some (.fresh (.object p.promise)) ∧
    p.record.creationOrder = [key "promise",fieldName false,fieldName true] ∧
    ∀ reject, p.record.own (fieldName reject) = some (.fresh (.object (p.functions.select reject))) := by
  refine ⟨p.functions.world.heap.node_allocate _,rfl,rfl,?_⟩
  intro reject
  cases reject <;> rfl

theorem published_function (h : World) (s : Memory) (reject : Bool) :
    let p := allocate h s
    let id := p.functions.select reject
    p.publish.2.heap.node id = some (PromiseCallable.layout (.resolving reject)) ∧
    p.publish.2.role id = .builtIn ∧ id ≠ p.publish.1 := by
  let initial := (h.fresh .plain {prototype := some proto}).2
  let p := allocate h s
  have prior : PromiseCallable.Resident p.functions.world (p.functions.select reject)
      (.resolving reject) := PromiseCallable.selected initial .resolving reject
  have ne : p.functions.select reject ≠ p.publish.1 := by
    intro eq
    have before := prior.own
    rw [eq] at before
    have absent : p.functions.world.heap.node p.publish.1 = none :=
      p.functions.world.heap.allocate_fresh p.record
    rw [absent] at before
    cases before
  refine ⟨Heap.allocate_preserves prior.own p.record,?_,ne⟩
  change GeneratorMeta.slot (p.functions.select reject)
      ((p.publish.1,.plain) :: p.functions.world.slots) = .builtIn
  rw [GeneratorMeta.slot,ite_eq_right ne]
  exact prior.role

def Pending.call (p : Pending) (s : Memory) (id : ObjectId) (value : Async.Value) : Option Memory :=
  if id = p.functions.first then s.attempt p.cap (.fulfilled value)
  else if id = p.functions.second then s.attempt p.cap (.rejected value)
  else none

theorem channel {p : Pending} (distinct : p.functions.first ≠ p.functions.second)
    (s : Memory) (reject : Bool) (v : Async.Value) :
    p.call s (p.functions.select reject) v = s.attempt p.cap (Async.outcome reject v) := by
  cases reject with
  | false =>
    change p.call s p.functions.first v = _
    rw [Pending.call,ite_eq_left rfl]
    rfl
  | true =>
    change p.call s p.functions.second v = _
    rw [Pending.call,ite_eq_right (Ne.symm distinct),ite_eq_left rfl]
    rfl

theorem shared_once (h : World) (s t : Memory) (first second : Bool) (v later : Async.Value)
    (step : let p := allocate h s; p.call p.tasks (p.functions.select first) v = some t) :
    let p := allocate h s
    t.claimed.contains p.cap.token = true ∧
      p.call t (p.functions.select second) later = some t := by
  let p := allocate h s
  have ne : p.functions.first ≠ p.functions.second := (separate h s).2.2.1
  change p.call p.tasks (p.functions.select first) v = some t at step
  rw [channel ne] at step
  refine ⟨PromiseMethod.committed step,?_⟩
  change p.call t (p.functions.select second) later = some t
  rw [channel ne]
  exact PromiseMethod.resolve_once step _

end JsProof.Test262.PromiseSurface
