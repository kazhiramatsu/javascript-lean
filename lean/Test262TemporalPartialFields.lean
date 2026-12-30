import ObjectTemporalPartialGate
import Test262TemporalRelations
import Test262TemporalTypes

/-!
A partial update first excludes calendar and timeZone. Only the last
case scans the receiver's ISO field names, in UTF-16 order. An object
with only plural properties gets as far as the empty-record error.
The old fields are internal data and cannot supply missing input.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalPartial
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii guarded unpack)
open TemporalInvalid (Realm Site Ready)
open TemporalTypes (TypeErrorInfo Global Clean Part Bag Atom readValue Sample)
open Objects.Temporal.Partial (Getter Property excluded)
open ISO.Bounds (Stamp)
open TemporalRelations (Source Definition Suitable)
variable {S : Type} {w t u : World S} {r : Realm} {f g : Family} {e : TypeErrorInfo}
  {i j : ObjectId} {xs : Bag} {x : V} {strict : Bool}

/-- Values observed by the gate must agree with ordinary [[Get]] at the current heap. -/
def Reads (w : World S) (i : ObjectId) (k : Part) (x : V) :=
  ∃ fuel, ∀ call, Get call w.heap i k.key (.object i) fuel (.normal x,w.heap)

def Fields (w : World S) (i : ObjectId) (xs : Bag) :=
  ∀ k, Reads w i k (readValue (TemporalTypes.lookup k xs))

theorem fields (obj : TemporalTypes.Stored r xs i w) (clean : Clean r w) :
    Fields w i xs := fun k => ⟨2,obj.read clean k⟩

def empty (f : Family) (xs : Bag) : Bool :=
  (TemporalTypes.fields true f).all (fun k => (TemporalTypes.lookup k xs).isNone)

def refuses (f : Family) (xs : Bag) : Bool :=
  (TemporalTypes.lookup .calendar xs).isSome || (TemporalTypes.lookup .timeZone xs).isSome || empty f xs

inductive Unset (w : World S) (i : ObjectId) : List Part → Prop
  | nil : Unset w i []
  | cons {k ks} : Reads w i k .undef → Unset w i ks → Unset w i (k::ks)

theorem unset (seen : Fields w i xs) {ks : List Part}
    (ok : ks.all (fun k => (TemporalTypes.lookup k xs).isNone) = true) : Unset w i ks := by
  induction ks with
  | nil => exact .nil
  | cons k ks ih =>
    rw [List.all_cons,Bool.and_eq_true,Option.isNone_iff_eq_none] at ok
    have hr := seen k
    rw [ok.1] at hr
    exact .cons hr (ih ok.2)

def Stops (w : World S) (v : V) (get : Getter S) :=
  ∀ (A : Type) (next : Heap S → Option (Outcome S A)),
    Partial.require w get v next = some (.typeError,w.heap)

/-- The last branch reaches the field-list scan. The preceding branches never do. -/
inductive Rejected (f : Family) (w : World S) : V → Prop
  | early {v} : (∀ get, Stops w v get) → Rejected f w v
  | calendar {i : ObjectId} {x : V} : Reads w i .calendar x → Partial.absent x = false →
      (∀ get : Getter S, get i .calendar w.heap = some (.normal x,w.heap) →
        Stops w (.object i) get) → Rejected f w (.object i)
  | zone {i : ObjectId} {x : V} : Reads w i .calendar .undef → Reads w i .timeZone x →
      Partial.absent x = false →
      (∀ get : Getter S, get i .calendar w.heap = some (.normal .undef,w.heap) →
        get i .timeZone w.heap = some (.normal x,w.heap) → Stops w (.object i) get) →
      Rejected f w (.object i)
  | noFields {i : ObjectId} : Reads w i .calendar .undef → Reads w i .timeZone .undef →
      (∀ get : Getter S, get i .calendar w.heap = some (.normal .undef,w.heap) →
        get i .timeZone w.heap = some (.normal .undef,w.heap) →
        ∀ (A : Type) (next : Heap S → Option (Outcome S A)),
          Partial.require w get (.object i) next = next w.heap) →
      Unset w i (TemporalTypes.fields true f) → Rejected f w (.object i)

theorem present (a : Atom) : Partial.absent (readValue (some a)) = false := by cases a <;> rfl

theorem refused (slot : w.internal i = none) (seen : Fields w i xs)
    (ok : refuses f xs = true) : Rejected f w (.object i) := by
  have cal := seen .calendar
  cases hc : TemporalTypes.lookup .calendar xs with
  | some c =>
    rw [hc] at cal
    exact .calendar cal (present c) (fun _ hit _ => Partial.first slot hit (present c))
  | none =>
    rw [hc] at cal
    have zone := seen .timeZone
    cases hz : TemporalTypes.lookup .timeZone xs with
    | some z =>
      rw [hz] at zone
      exact .zone cal zone (present z) (fun _ a b _ => Partial.second slot a b (present z))
    | none =>
      rw [hz] at zone
      rw [refuses,hc,hz] at ok
      exact .noFields cal zone (fun _ a b _ => Partial.clear slot a b) (unset seen ok)

theorem branded (known : Ready r w g i) (no : excluded g = true) :
    Rejected f w (.object i) := by
  obtain ⟨v,slot,rfl,_⟩ := known
  exact .early fun get _ => Partial.branded slot no get

end JsProof.Test262.TemporalPartial
