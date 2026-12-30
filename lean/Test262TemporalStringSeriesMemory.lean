import Test262TemporalStringSeriesRealm

/-!
A fresh object stores its epoch nanoseconds and, only for the zoned
family, its zone identity. Extension preserves all reachable entries,
including the distinction between UTC and a numeric zero offset.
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

structure Memory (S : Type) where
  state : World S
  zones : Zones

variable {m n l : Memory S}

structure Ext (m n : Memory S) : Prop where
  heap : m.state.extendsHeap n.state
  frame : ∀ i o, m.state.heap.node i = some o → n.zones i = m.zones i

theorem Ext.plain (m : Memory S) {t : World S} (e : m.state.extendsHeap t) :
    Ext m ⟨t,m.zones⟩ := ⟨e,fun _ _ _ => rfl⟩

theorem Ext.refl (m : Memory S) : Ext m m :=
  ⟨World.unchanged _,fun _ _ _ => rfl⟩

theorem Ext.next (mn : Ext m n) (nl : Ext n l) : Ext m l :=
  ⟨World.append mn.heap nl.heap,fun i o h =>
    (nl.frame i o (mn.heap.2 i o h).1).trans (mn.frame i o h)⟩

def record (z : Bool) (b : Point) : ISO.Bounds.Stamp := ⟨b.payload z,b.zone,none⟩

theorem brand (z : Bool) (b : Point) : (b.payload z).family = family z := by cases z <;> rfl

structure Stored (r : Realm) (z : Bool) (m : Memory S) (b : Point) (i : ObjectId) : Prop where
  held : Held r m.state (PointValue z b) i
  valid : validInstant b.ns = true
  zone : m.zones i = if z then some b.zone else none

theorem Stored.ready (h : Stored r z m b i) : Ready r m.state (family z) i :=
  (brand z b) ▸ h.held.ready

theorem Stored.more (h : Stored r z m b i) (mn : Ext m n) : Stored r z n b i := by
  obtain ⟨_,_,_,_,node⟩ := h.ready
  exact ⟨h.held.more mn.heap,h.valid,(mn.frame _ _ node).trans h.zone⟩

structure Allocated (r : Realm) (z : Bool) (m : Memory S) (b : Point) (i : ObjectId)
    (n : Memory S) : Prop where
  made : Created r m.state (PointValue z b) i n.state
  saved : n.zones = store m.zones i (record z b)
  slots : Stored r z n b i

theorem allocate (r : Realm) (z : Bool) (m : Memory S) (valid : validInstant b.ns = true) :
    ∃ i n, Allocated r z m b i n ∧ Ext m n := by
  obtain ⟨i,t,made,h,mt⟩ := TemporalRound.create (p := PointValue z b) r m.state
    (StringSeries.Point.valid valid)
  let zs := store m.zones i (record z b)
  have saved : zs i = if z then some b.zone else none := by
    unfold zs store
    rw [ite_eq_left rfl]
    cases z <;> rfl
  refine ⟨i,⟨t,zs⟩,⟨made,rfl,h,valid,saved⟩,mt,?_⟩
  intro j o old
  apply TemporalZone.frame
  intro eq
  rw [← eq,made.2.2.1] at old
  cases old

def Copy (r : Realm) (z : Bool) (m n : Memory S) (b : Point) (i : ObjectId) :=
  Stored r z m b i ∧ ∃ j, Allocated r z m b j n ∧ j ≠ i

theorem copy (old : Stored r z m b i) : ∃ n, Copy r z m n b i ∧ Ext m n := by
  obtain ⟨j,n,made,mn⟩ := allocate r z m old.valid
  refine ⟨_,⟨old,_,made,?_⟩,mn⟩
  intro eq
  obtain ⟨_,_,_,_,node⟩ := old.ready
  rw [← eq,made.made.2.2.1] at node
  cases node

end JsProof.Test262.TemporalStringSeries
