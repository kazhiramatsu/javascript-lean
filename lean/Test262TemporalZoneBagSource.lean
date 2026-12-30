import Test262TemporalZoneBagRealm

/-!
A constructor source is a branded, zone-bearing object. Converting such
an object during a comparison creates a distinct copy. Reading an actual
property bag follows the other branch of ToTemporalZonedDateTime.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalZoneBag
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalTypes (Part Bag Atom Stored Access Clean)
open TemporalInvalid (Realm Site Live text)
open ZoneString (Zone label)
open ISO.Bounds (zoneNS)
open TemporalZone (Expected Form Zones)
open TemporalTransfer (Bound)
open TemporalTransfer (Endpoints Output record)

variable {S : Type} {w u t : World S} {r : Realm} {s : Bool} {k : Kind}
  {x : Text} {z : Zone} {d : Civil} {i j : ObjectId} {a : Item} {b : Option Point}

def Peer (r : Realm) (w : World S) (b : Option Point) (i : ObjectId) :=
  ∀ p, b = some p → TemporalInvalid.Ready r w .zonedDateTime i ∧
    w.internal i = some (.zonedUTC p.n) ∧ p.check = true

theorem Peer.later (h : Peer r w b i) (ext : w.extendsHeap t) : Peer r t b i := by
  intro p eq
  obtain ⟨ready,slot,ok⟩ := h p eq
  have kept := ready.preserved ext
  obtain ⟨_,_,_,_,node⟩ := ready
  exact ⟨kept,(ext.2 _ _ node).2.trans slot,ok⟩

structure Allocated (r : Realm) (w : World S) (n : Int) (z : Zone) (i : ObjectId)
    (t : World S) : Prop where
  effect : w.create r.prototype (.zonedUTC n) = some (i,t)
  created : w.Created r.prototype (.zonedUTC n) i t
  readable : ∀ zs, Output (ends r) t i z (TemporalZone.store zs i (record n z)) ∧
    ∀ j, i ≠ j → TemporalZone.store zs i (record n z) j = zs j

theorem allocate (h : State r k w) (z : Zone) {n : Int} (ok : validInstant n = true) :
    ∃ i t, Allocated r w n z i t ∧ w.extendsHeap t := by
  obtain ⟨j,t,hit,c⟩ := World.created w r.prototype (v := .zonedUTC n) ok
  have ext := c.2.2.2.2.2.2
  refine ⟨j,t,⟨hit,c,fun zs => ⟨getter (h.later ext) c zs,?_⟩⟩,ext⟩
  intro i ne
  simp [TemporalZone.store,ne]

inductive Prepared (s : Bool) (r : Realm) (w : World S) :
    Option Point → ObjectId → World S → Prop where
  | absent : Prepared s r w none r.ctor w
  | present {p : Point} {i : ObjectId} {t : World S} :
      TemporalBuiltin.Resolved s w.heap r.root r.ctor (.ctor "ZonedDateTime") →
      r.calls r.ctor = true → ZoneString.identifier p.raw = some (.valid p.zone) →
      ZoneString.bounded p.zone → Allocated r w p.n p.zone i t →
      Bound s p.name (.object i) → Prepared s r w (some p) i t

theorem prepare (s : Bool) (h : State r k w) (ok : b.all Point.check = true) :
    ∃ i t, Prepared s r w b i t ∧ Peer r t b i ∧ w.extendsHeap t := by
  cases b with
  | none => exact ⟨_,_,.absent,(by intro p eq; cases eq),World.unchanged _⟩
  | some p =>
    change p.check = true at ok
    have good := ok
    rw [Point.check,Bool.and_eq_true,decide_eq_true_eq] at good
    obtain ⟨j,t,c,ext⟩ := allocate h p.zone good.1
    refine ⟨j,t,.present (TemporalBuiltin.resolved _ (.ctor h.active.first)) h.construct good.2
      (ZoneString.valid_identifier good.2) c (TemporalTransfer.bound _ _ _),?_,ext⟩
    intro q eq
    cases eq
    have hit := c.created
    exact ⟨⟨_,hit.2.2.2.1,rfl,hit.1,hit.2.2.1⟩,hit.2.2.2.1,ok⟩

def Copy (r : Realm) (b : Option Point) (i : ObjectId) (enabled : Bool)
    (w t : World S) :=
  if enabled then ∃ p j, b = some p ∧ w.internal i = some (.zonedUTC p.n) ∧
    w.slots i .zonedDateTime = true ∧ Allocated r w p.n p.zone j t ∧ i ≠ j
  else w = t

theorem copy (h : State r k w) (peer : Peer r w b i) (ok : setup k b = true)
    (enabled : Bool) (only : enabled = true → k = .compare) :
    ∃ t, Copy r b i enabled w t ∧ w.extendsHeap t := by
  cases enabled with
  | false => exact ⟨_,rfl,World.unchanged _⟩
  | true =>
    cases b with
    | none => rw [only rfl] at ok; cases ok
    | some p =>
      obtain ⟨ready,slot,valid⟩ := peer p rfl
      obtain ⟨j,t,a,ext⟩ := allocate h p.zone (Bool.and_eq_true_iff.mp valid).1
      refine ⟨t,⟨p,j,rfl,slot,ready.branded,a,?_⟩,ext⟩
      intro e
      obtain ⟨_,_,_,_,node⟩ := ready
      have fresh := a.created.2.1
      rw [← e,node] at fresh
      contradiction

end JsProof.Test262.TemporalZoneBag
