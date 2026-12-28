import Test262TemporalSubclassCreate

/-!
The selected constructor is varied separately from the slots used by
the method. Prepare an instance, resolve the actual method, invoke it
with its original receiver and verify that every old heap entry and
callback state survives. Calling through the subclass also requires
the inherited method to be visible on the subclass constructor.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalSubclass
open Objects Objects.Temporal
open TemporalConstruct (Input Literal)
open GeneratorMeta (ascii key V)
open Values (Text)
open TemporalBuiltin (Resolved)

variable {S : Type} {w z t : World S} {r : Realm} {p : Program} {c : Trial}
  {b : Option Payload} {y : ResultValue} {i : ObjectId} {s : Bool} {receiver : V}

def start (w : World S) (r : Realm) (c : Trial) (b : Option Payload) : World S × V :=
  let a := names w
  let u := scaffold w r c
  match b with
  | none => (u,c.direct a.id a.fn a.sym)
  | some v =>
    let d := a.desc c
    (install u r c d v,.object (decorate u r c d).heap.nodes.length)

def Reached (w : World S) (r : Realm) (p : Program) (c : Trial) (b : Option Payload)
    (z : World S) (receiver : V) : Prop :=
  match b with
  | none =>
    p.request.init = none ∧
    (c = .staticSubclass → MethodRead z p.request (names w).fn r.method)
  | some v =>
    ∃ xs j, p.request.init = some xs ∧ (Input.mk p.request.family xs).Valid v ∧
      receiver = .object j ∧ Prepared (scaffold w r c) r c ((names w).desc c) v j z ∧
      MethodRead z p.request j r.method

structure Entered (w : World S) (r : Realm) (p : Program) (c : Trial)
    (b : Option Payload) (z : World S) (receiver : V) : Prop where
  endState : start w r c b = (z,receiver)
  keeps : w.extendsHeap z
  resolve : Reached w r p c b z receiver
  read : readSlots p.request z receiver = some b

theorem enter (c : Trial) (good : Computed p b y) (live : Live r p.request w)
    (sep : Separate p.request) : ∃ z receiver, Entered w r p c b z receiver := by
  have sc := scaffolded w r c
  have next := live.preserved sc.1
  cases h : p.request.init with
  | none =>
    have eq := good.static h
    subst b
    refine ⟨_,_,rfl,sc.1,⟨h,?_⟩,staticReceiver _ h _ _⟩
    intro sub
    subst c
    exact staticRead next h sc.2.2.1
  | some xs =>
    obtain ⟨v,eq,init⟩ := good.instanceData h
    subst b
    have a := installed (scaffold w r c) r c ((names w).desc c) v
    have yes : p.request.init.isSome = true := by rw [h]; rfl
    exact ⟨_,_,rfl,World.append sc.1 a.before,
      ⟨xs,_,h,init,rfl,a,methodRead a (next.preserved a.before) sep yes⟩,
      instanceReceiver yes a.data init.2.2.1⟩

structure Returned (s : Bool) (r : Realm) (p : Program) (c : Trial) (y : ResultValue)
    (z : World S) (receiver : V) (i : ObjectId) (t : World S) : Prop where
  parent : Resolved s z.heap r.root r.parent (.instanceProto p.request.family.name)
  method : Resolved s z.heap r.root r.method p.request.target
  normal : invoke r p.request z receiver = some (y,i,t)
  result : Allocated r y z i t
  unchanged : t.heap.extra = z.heap.extra
  observations : c.observes = true → ∃ v, t.internal i = some v ∧
    v = y.payload ∧ Observed y p.expect

theorem returnValue (s : Bool) (good : Computed p b y) (live : Live r p.request w)
    (a : Entered w r p c b z receiver) : ∃ i t, Returned s r p c y z receiver i t := by
  obtain ⟨i,t,alloc⟩ := allocate r z good.valid
  obtain ⟨path,method⟩ := (live.preserved a.keeps).read s
  exact ⟨i,t,path,method,invoked good alloc a.read,alloc,alloc.sameState.1,
    fun _ => ⟨_,alloc.createdObject.2.2.2.1,rfl,good.result⟩⟩

theorem Returned.unique {k u v} (one : Returned s r p c y z receiver i t)
    (another : invoke r p.request z receiver = some (v,k,u)) : y = v ∧ i = k ∧ t = u := by
  obtain ⟨a,b⟩ := Prod.mk.inj (Option.some.inj (one.normal.symm.trans another))
  exact ⟨a,Prod.mk.inj b⟩

end JsProof.Test262.TemporalSubclass
