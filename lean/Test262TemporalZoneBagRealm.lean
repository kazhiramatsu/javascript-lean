import Test262TemporalZoneBagSyntax

/-!
The constructor, method, inherited properties and RangeError prototype
share a single realm. Preserve all these lookups under heap extension.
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

structure State (r : Realm) (k : Kind) (w : World S) : Prop where
  active : Live r k.site w
  construct : r.calls r.ctor = true
  clean : Clean r w
  zone : IntrinsicOwn.HasSlot w.heap (r.prototype .zonedDateTime)
    (key "timeZoneId") (TemporalGetter.field 8)
  blank : IntrinsicOwn.HasSlot w.heap (r.prototype .duration)
    (key "blank") (TemporalGetter.field 10)
  called : r.calls 8 = true ∧ r.calls 10 = true

variable {S : Type} {w u t : World S} {r : Realm} {s : Bool} {k : Kind}
  {x : Text} {z : Zone} {d : Civil} {i j : ObjectId} {a : Item} {b : Option Point}

theorem State.later (h : State r k w) (keep : w.extendsHeap t) : State r k t :=
  ⟨h.active.preserved keep,h.construct,h.clean.preserved keep,TemporalBrand.keeps keep h.zone,
    TemporalBrand.keeps keep h.blank,h.called⟩

def realm : Realm :=
  ⟨⟨0,1,2,3,fun f => if f = .duration then 9 else 4,5,fun i => [3,5,7,8,10].contains i⟩,6,7⟩

def world (k : Kind) : World Unit :=
  let zoned := (TemporalInvalid.Example.box k.op.name 5).put (key "timeZoneId")
    (TemporalGetter.field 8)
  let duration := ({} : Object).put (key "blank") (TemporalGetter.field 10)
  ⟨⟨[TemporalInvalid.Example.box "ZonedDateTime" 3,{}, {},TemporalInvalid.Example.ctor k.site,
    zoned,{},TemporalInvalid.Example.box "constructor" 7,{},{},duration,{}],()⟩,fun _ => none,0⟩

theorem live (k : Kind) : State realm k (world k) := by
  cases k <;> exact ⟨⟨⟨_,rfl,rfl⟩,⟨_,rfl,rfl⟩,⟨_,rfl,rfl⟩,rfl,⟨_,rfl,rfl⟩⟩,rfl,
    ⟨_,rfl,rfl,fun _ => rfl⟩,⟨_,rfl,rfl⟩,⟨_,rfl,rfl⟩,rfl,rfl⟩

def ends (r : Realm) : Endpoints := ⟨r.ctor,8⟩

theorem getter {n : Int} (h : State r k t) (made : w.Created r.prototype (.zonedUTC n) i t)
    (zs : Zones) : Output (ends r) t i z (TemporalZone.store zs i (record n z)) := by
  obtain ⟨_,_,node,slot,brand,_⟩ := made
  constructor
  · intro call dispatch
    obtain ⟨_,parent,own⟩ := h.zone
    refine ⟨_,Search.parent node rfl rfl (.own parent own),?_⟩
    rw [← dispatch]
    exact Objects.Read.getter
  · change t.slots i .zonedDateTime = true at brand
    rw [Objects.Temporal.accepted brand]
    have stored : TemporalZone.store zs i (record n z) i = some z := by
      rw [TemporalZone.store,ite_eq_left rfl]; rfl
    have value : TemporalZone.field (TemporalZone.store zs i (record n z)) t i =
        some (text (label z)) := by
      rw [TemporalZone.field,slot]
      rw [stored]
      rfl
    change Option.map _ (TemporalZone.field _ t i) = _
    rw [value]; rfl

end JsProof.Test262.TemporalZoneBag
