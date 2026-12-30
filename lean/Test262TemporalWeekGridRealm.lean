import Test262TemporalWeekGridCheck
import Test262TemporalStringPrecisionCall

/-!
The ZonedDateTime case also installs the PlainDateTime factory, constructor and conversion method. Plain getters use the ordinary accessor environment unchanged.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalWeekGrid
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalAccessor (Site Source Realm Live Lookup Converted Obtained)
open Projection (Scalar)
open TemporalLex (Reader take word string endTest)
open GeneratorMeta (key V ascii)
variable {S : Type} {w u t z : World S} {i j : ObjectId} {s : Site} {r : Realm}
  {a : Row} {b : Block} {l : Loop} {p : Program} {x : Receiver} {v y : Payload}
  {strict : Bool} {k : Nat}
open TemporalBuiltin (ValueSlot PrototypeSlot)
open TemporalStringPrecision (Bound bound)

structure Extra where
  ctor : ObjectId
  factory : ObjectId
  method : ObjectId

structure Links (r : Realm) (e : Extra) (w : World S) : Prop where
  ctor : ValueSlot w.heap r.root "PlainDateTime" e.ctor
  fromString : ValueSlot w.heap e.ctor "from" e.factory
  prototype : PrototypeSlot w.heap e.ctor (r.proto .dateTime)
  method : ValueSlot w.heap (r.proto .dateTime) "toZonedDateTime" e.method
  calls : r.calls e.ctor = true ∧ r.calls e.factory = true ∧ r.calls e.method = true

variable {e : Extra}

theorem Links.keep (h : Links r e w) (ext : w.extendsHeap t) : Links r e t :=
  ⟨TemporalBrand.keeps ext h.ctor,TemporalBrand.keeps ext h.fromString,
    TemporalBrand.keeps ext h.prototype,TemporalBrand.keeps ext h.method,h.calls⟩

structure Home (r : Realm) (e : Extra) (s : Site) (w : World S) : Prop where
  live : Live r s w
  link : s.family = .zonedDateTime → Links r e w

theorem Home.keep (h : Home r e s w) (ext : w.extendsHeap t) : Home r e s t :=
  ⟨h.live.later ext,fun zone => (h.link zone).keep ext⟩

open TemporalAccessor.Example (ctor proto)
open TemporalBuiltin.Example (box owner)

def handles : Extra := ⟨5,7,8⟩

def initial (s : Site) : Realm :=
  if s.family = .zonedDateTime then
    ⟨0,1,(fun f => if f = .dateTime then 6 else 2),3,4,
     fun i => [1,3,4,5,7,8].contains i⟩
  else TemporalAccessor.Example.realm

def root := (box "ZonedDateTime" 1).put (key "PlainDateTime") (.data (.object 5) true false true)
def plainCtor := (owner 6).put (key "from") (.data (.object 7) true false true)

def world (s : Site) : World Unit :=
  if s.family = .zonedDateTime then
    ⟨⟨[root,ctor,proto s,{},{},plainCtor,box "toZonedDateTime" 8,{},{}],()⟩,
      fun _ => none,0⟩
  else TemporalAccessor.Example.world s

theorem possible (s : Site) : Home (initial s) handles s (world s) := by
  by_cases z : s.family = .zonedDateTime
  · obtain ⟨f,k⟩ := s
    change f = _ at z
    subst f
    exact ⟨⟨⟨root,rfl,rfl⟩,⟨ctor,rfl,rfl⟩,⟨ctor,rfl,rfl⟩,
        ⟨proto _,rfl,Object.own_put _ _ _⟩,rfl,rfl,rfl⟩,
      fun _ => ⟨⟨root,rfl,rfl⟩,⟨plainCtor,rfl,rfl⟩,⟨plainCtor,rfl,rfl⟩,
        ⟨box "toZonedDateTime" 8,rfl,rfl⟩,rfl,rfl,rfl⟩⟩
  · rw [initial,world,ite_eq_right z,ite_eq_right z]
    exact ⟨TemporalAccessor.Example.live s,fun hit => False.elim (z hit)⟩

end JsProof.Test262.TemporalWeekGrid
