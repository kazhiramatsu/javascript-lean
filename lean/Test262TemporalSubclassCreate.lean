import Test262TemporalSubclassLookup

/-!
For the admitted methods the result is allocated by the intrinsic
constructor. Triggering the receiver or a species hook would be
observable in the caller's state. The frame and alias properties below
hold for every initial heap, including arbitrary callback state.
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

variable {S : Type} {r : Realm} {p : Program} {b : Option Payload} {y : ResultValue}
  {z t : World S} {i : ObjectId}

def readSlots (q : Request) (z : World S) (self : V) : Option (Option Payload) :=
  if q.init.isSome then
    match self with
    | .object id =>
      match z.internal id with
      | none => none
      | some v => if v.family = q.family then some (some v) else none
    | _ => none
  else some none

theorem staticReceiver (q : Request) (s : q.init = none) (z : World S) (self : V) :
    readSlots q z self = some none := by unfold readSlots; rw [s]; rfl

theorem instanceReceiver {q : Request} {v : Payload} (s : q.init.isSome = true)
    (data : z.internal i = some v) (family : v.family = q.family) :
    readSlots q z (.object i) = some (some v) := by
  unfold readSlots
  rw [ite_eq_left s]
  dsimp only
  rw [data]
  exact ite_eq_left family

def create (r : Realm) (v : ResultValue) (z : World S) :=
  z.create (fun _ => r.parent) v.payload

def invoke (r : Realm) (q : Request) (z : World S) (self : V) :
    Option (ResultValue × ObjectId × World S) := do
  let input ← readSlots q z self
  let answer ← q.invoke input
  let (i,t) ← create r answer z
  return (answer,i,t)

theorem independent (q : Request) (s : q.init = none) (r : Realm) (z : World S) (x y : V) :
    invoke r q z x = invoke r q z y := by
  rw [invoke,invoke,staticReceiver q s z x,staticReceiver q s z y]

structure Allocated (r : Realm) (y : ResultValue) (z : World S) (i : ObjectId) (t : World S) : Prop where
  creates : create r y z = some (i,t)
  createdObject : World.Created z (fun _ => r.parent) y.payload i t
  prototype : Lineage.direct t.heap i = some (.normal (.object r.parent),t.heap)
  inherits : Lineage.contains t.heap i r.parent = some true
  membership : Reach t.heap i r.parent

theorem allocate (r : Realm) (z : World S) (ok : y.payload.valid = true) :
    ∃ i t, Allocated r y z i t := by
  obtain ⟨i,t,created,instanceData⟩ := World.created z (fun _ => r.parent) ok
  have node := instanceData.2.2.1
  have inherits : Lineage.contains t.heap i r.parent = some true := by
    have h := created
    rw [World.create,ite_eq_left ok] at h
    cases h
    rw [Lineage.contains,node]
    change Prototypes.walk _ _ (some r.parent) (z.heap.nodes ++ [_]).length = _
    rw [List.length_append]
    exact ite_eq_left rfl
  exact ⟨i,t,created,instanceData,Lineage.direct_iff.mpr ⟨_,node,rfl⟩,inherits,
    (Lineage.contains_iff inherits).mp rfl⟩

theorem Allocated.sameState (a : Allocated r y z i t) :
    t.heap.extra = z.heap.extra ∧ z.extendsHeap t :=
  ⟨a.createdObject.2.2.2.2.2.2.1,a.createdObject.2.2.2.2.2.2⟩

theorem Allocated.distinct (a : Allocated r y z i t) {j o} (used : z.heap.node j = some o) :
    i ≠ j ∧ t.heap.node j = some o ∧ t.internal j = z.internal j := by
  refine ⟨?_,a.sameState.2.2 j o used⟩
  intro eq
  subst i
  have h := a.createdObject.2.1
  rw [used] at h
  cases h

theorem invoked {self : V} (result : Computed p b y) (a : Allocated r y z i t)
    (input : readSlots p.request z self = some b) :
    invoke r p.request z self = some (y,i,t) := by
  rw [invoke,input]
  change (p.request.invoke b).bind _ = _
  rw [result.invoked]
  change (create r y z).bind _ = _
  rw [a.creates]
  rfl

end JsProof.Test262.TemporalSubclass
