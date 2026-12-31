import Test262TemporalInstantBoundsRealm

/-!
TemporalHelpers.assertInstantsEqual checks two instances and invokes the actual receiver's equals. ToTemporalInstant on the other instance makes a fresh copy. Compare the receiver and copy by their epoch slots, with a general result for unequal inputs as well.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalInstantBounds
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key)
open TemporalInstantInput (Entry Steps Caught)
open TemporalAccessor (Source Converted)
open TemporalBuiltin (ValueSlot)
open TemporalInstantInput (Realm Live)
variable {S : Type} {r : Realm} {w t z : World S} {fn i j k : ObjectId} {n m : Int}

def copy (r : Realm) (w : World S) (j : ObjectId) : Option (ObjectId × World S) := do
  let some (.instant y) := w.internal j | none
  w.create r.proto (.instant y)

def equals (r : Realm) (w : World S) (i j : ObjectId) :
    Option (Bool × World S) := do
  guard (w.slots i .instant)
  let (k,t) ← copy r w j
  let some (.instant x) := t.internal i | none
  let some (.instant y) := t.internal k | none
  return (decide (x = y),t)

structure Copied (r : Realm) (w : World S) (j k : ObjectId) (m : Int) (t : World S) : Prop where
  read : w.internal j = some (.instant m)
  result : copy r w j = some (k,t)
  created : World.Created w r.proto (.instant m) k t
  fresh : j ≠ k
  original : Present r t j m
  replica : Present r t k m

theorem copied (h : Present r w j m) :
    ∃ k t, Copied r w j k m t ∧ w.extendsHeap t := by
  have valid : (Payload.instant m).valid = true := h.valid
  obtain ⟨k,t,hit,made⟩ := World.created w r.proto valid
  have ext := made.2.2.2.2.2.2
  refine ⟨k,t,⟨h.slot,?_,made,h.distinct made,h.later ext,present made⟩,ext⟩
  rw [copy,h.slot]
  exact hit

theorem compared (a : Present r w i n) (rep : Copied r w j k m t) :
    equals r w i j = some (decide (n = m),t) := by
  have h := a.later rep.created.2.2.2.2.2.2
  unfold equals
  rw [a.brand]
  change (copy r w j >>= _) = _
  rw [rep.result]
  dsimp only [Bind.bind,Option.bind]
  rw [h.slot,rep.replica.slot]
  rfl

structure Helper (r : Realm) (fn : ObjectId) (w : World S) (i j : ObjectId)
    (n : Int) (t : World S) : Prop where
  expected : Target.Instance w.heap r.ctor j
  actual : Target.Instance w.heap r.ctor i
  lookup : ∀ call, Get call w.heap i (key "equals") (.object i) 2
    (.normal (.object fn),w.heap)
  gate : w.slots i .instant = true
  converted : ∃ k, i ≠ k ∧ Copied r w j k n t
  value : equals r w i j = some (true,t)

theorem helper (live : Ready r fn w) (a : Present r w i n) (b : Present r w j n) :
    ∃ t, Helper r fn w i j n t ∧ w.extendsHeap t := by
  obtain ⟨k,t,step,ext⟩ := copied b
  have out := compared a step
  rw [decide_eq_true (Eq.refl n)] at out
  exact ⟨t,⟨b.instanceOf live,a.instanceOf live,a.method live,a.brand,
    ⟨k,a.distinct step.created,step⟩,out⟩,ext⟩

end JsProof.Test262.TemporalInstantBounds
