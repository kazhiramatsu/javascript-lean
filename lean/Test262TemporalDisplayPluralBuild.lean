import Test262TemporalDisplayPluralRead

/-!
The script creates the receiver and argument array. The helper then allocates its dictionary. Completion preserves the receiver payload and the contents of both collections.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDisplayPlural
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalConstruct (Input Literal)
open TemporalInvalid (Realm Site Live Ready)
open TemporalLex (take Reader word string arrow)
open TemporalPrecision (Bag Pristine)
open TemporalStringPrecision (Query Saved Observed Bound bound site settings)
open Objects.Temporal.Options (Field Measure)
open Objects.Temporal.StringPrecision (Setting printValue displayDuration Printed)
open Resolution (singular plural names)
open GeneratorMeta (key V ascii)
variable {v : Payload} {s x y : Text} {xs : List Text} {f : Family} {u : Measure}
variable {cfg : Setting}
variable {S : Type} {r : Realm} {fn i j k m n off a : ObjectId} {w t z h : World S}
variable {strict : Bool}
variable {p : Program} {input : Input} {name : String}

structure Built (strict : Bool) (r : Realm) (input : Input) (v : Payload)
    (i : ObjectId) (w t : World S) : Prop where
  resolved : TemporalBuiltin.Resolved strict w.heap r.root r.ctor (.ctor input.family.name)
  values : input.Valid v
  fresh : w.create r.prototype v = some (i,t)
  stored : w.Created r.prototype v i t
  saved : Saved r t v i
  ext : w.extendsHeap t

theorem build (strict : Bool) (live : Live r (site input.family) w)
    (ok : input.evaluate = some v) : ∃ i t, Built strict r input v i w t := by
  have data := TemporalConstruct.valid ok
  obtain ⟨i,t,fresh,created⟩ := World.created w r.prototype data.2.2.2
  have slot := created.2.2.2.1
  exact ⟨i,t,TemporalBuiltin.resolved strict (.ctor live.first),data,fresh,created,
    ⟨⟨v,slot,rfl,created.1,created.2.2.1⟩,slot⟩,created.2.2.2.2.2.2⟩

structure Run (strict : Bool) (r : Realm) (fn : ObjectId) (p : Program) (v : Payload)
    (i a m : ObjectId) (w h t z : World S) : Prop where
  make : Built strict r p.input v i w h
  receiver : Bound strict p.receiver (.object i)
  data : TemporalTypes.Literal r h (p.units.map str) a t
  names : Bound strict "validUnits" (.object a)
  fresh : t.heap.node m = none
  position : m = t.heap.nodes.length
  visits : Loop strict r fn v i m a (p.units.map str).length 0 p.units
    (t.push (dictionary r.objectProto) none) z
  last : Saved r z v i
  array : TemporalTypes.Available z a (p.units.map str).length 0 (p.units.map str)
  same : Holds r z m
  later : w.extendsHeap z

end JsProof.Test262.TemporalDisplayPlural
