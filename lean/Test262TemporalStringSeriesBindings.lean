import Test262TemporalStringSeriesMemory

/-!
Constructor bindings refer to stable object identities. The peer
used in the second comparison is the original object, even after
several successful and failing conversions.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalStringSeries
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalZoneBag (Kind)
open TemporalInvalid (Realm Site Live)
open Objects.Temporal.StringSeries (Point family equal difference Parsed)
open ZoneString (Zone label)
variable {S : Type} {s : Signature} {z : Bool} {r : Realm}
  {p : Program} {a : Anchor} {q : Probe} {as : List Anchor} {x : Text} {b c : Point}
  {i j k : ObjectId} {strict : Bool} {host : Host}
open TemporalZone (Zones store)
open TemporalRound (Held Created)
open TemporalInvalid (Ready Caught)
open TemporalTransfer (Bound bound)
variable {m n l : Memory S}

abbrev Names := String → ObjectId

def add (a : Anchor) (i : ObjectId) (tail : Names) : Names :=
  fun name => if a.name == name then i else tail name

def Present (r : Realm) (z : Bool) (as : List Anchor) (ids : Names) (m : Memory S) :=
  ∀ x a, find x as = some a → Stored r z m a.point (ids x)

variable {ids : Names}

theorem Present.more (found : Present r z as ids m) (e : Ext m n) : Present r z as ids n :=
  fun x a hit => (found x a hit).more e

theorem Present.extend (found : Present r z as ids m) (v : Stored r z m a.point i) :
    Present r z (a::as) (add a i ids) m := by
  intro name obj hit
  unfold find at hit
  rw [List.find?_cons] at hit
  unfold add
  by_cases eq : (a.name == name) = true
  · rw [eq] at hit
    rw [ite_eq_left eq]
    cases hit
    exact v
  · rw [Bool.eq_false_iff.mpr eq] at hit
    rw [ite_eq_right eq]
    exact found name obj hit

structure Init (strict : Bool) (r : Realm) (s : Signature) (a : Anchor)
    (m : Memory S) (i : ObjectId) (n : Memory S) : Prop where
  lookup : TemporalBuiltin.Resolved strict m.state.heap r.root r.ctor (.ctor s.site.family.name)
  callable : r.calls r.ctor = true
  args : TemporalRound.Converted (a.input s.zoned) (PointValue s.zoned a.point)
  allocation : Allocated r s.zoned m a.point i n
  binding : Bound strict a.name (.object i)

inductive Setup (strict : Bool) (r : Realm) (s : Signature) :
    List Anchor → Memory S → Names → Memory S → Prop
  | empty {m : Memory S} : Setup strict r s [] m (fun _ => 0) m
  | cons {a : Anchor} {as : List Anchor} {m l n : Memory S} {i : ObjectId} {ids : Names} : Init strict r s a m i l → Setup strict r s as l ids n →
    Setup strict r s (a::as) m (add a i ids) n

theorem setup (strict : Bool) (h : Home host s m.state)
    (ok : as.all (Anchor.valid s.zoned) = true) :
    ∃ ids n, Setup strict host.realm s as m ids n ∧
      Present host.realm s.zoned as ids n ∧ Ext m n := by
  induction as generalizing m with
  | nil => exact ⟨_,_,.empty,fun _ _ he => (by cases he),Ext.refl _⟩
  | cons a as ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    have valid := (converted ok.1).valid
    have time : validInstant a.point.ns = true := by
      cases z : s.zoned <;> rw [z] at valid <;> exact valid
    obtain ⟨i,l,made,ml⟩ := allocate host.realm s.zoned m time
    obtain ⟨ids,n,rest,keep,ln⟩ := ih (m := l) (h.more ml.heap) ok.2
    have init : Init strict host.realm s a m i l :=
      ⟨TemporalBuiltin.resolved strict (.ctor h.site.first),h.construct,converted ok.1,made,bound strict a.name (.object i)⟩
    exact ⟨_,_,.cons init rest,keep.extend (made.slots.more ln),ml.next ln⟩

end JsProof.Test262.TemporalStringSeries
