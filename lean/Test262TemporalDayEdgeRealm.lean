import Test262TemporalDayEdgeCheck

/-!
Lookup through a single ZonedDateTime prototype throughout the script. Use an accessor descriptor for hoursInDay. The getter receives the original object, while the other lookups return callable data values.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDayEdge
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.DayEdge
open TemporalLex (take Reader word string arrow)
open TemporalPrecision (Bag)
open GeneratorMeta (key V)
open TemporalRoundGuard (config)
open TemporalInvalid (Realm Live Site Ready Caught)
open TemporalRound (Point Held Created)
open TemporalPrecision (Pristine Seen)
open RoundGuard (Settings Inspected decideBag)
variable {S : Type} {w u v t z : World S} {i j fn : ObjectId} {r : Realm}
  {p : Local} {x : Receiver} {b : Bag} {opts : Option Bag} {a : Action} {q : Row}
open IntrinsicOwn (HasSlot)
open TemporalBuiltin (ValueSlot)
open ISO.Bounds (zoneNS)

def site : Site := ⟨.zonedDateTime,.round⟩

structure Env where
  base : Realm
  functionProto : ObjectId
  start : ObjectId
  equals : ObjectId
  withTime : ObjectId
  hours : ObjectId

def Env.proto (e : Env) := e.base.prototype .zonedDateTime

structure Home (e : Env) (w : World S) : Prop where
  main : Live e.base site w
  plain : Pristine e.base e.functionProto w
  start : ValueSlot w.heap e.proto "startOfDay" e.start
  equals : ValueSlot w.heap e.proto "equals" e.equals
  withTime : ValueSlot w.heap e.proto "withPlainTime" e.withTime
  hours : HasSlot w.heap e.proto (key "hoursInDay") (.accessor (some e.hours) none false true)
  callable : e.base.calls e.base.ctor = true ∧ e.base.calls e.start = true ∧
    e.base.calls e.equals = true ∧ e.base.calls e.withTime = true ∧ e.base.calls e.hours = true

variable {e : Env}

theorem Home.more (h : Home e w) (ext : w.extendsHeap t) : Home e t :=
  ⟨h.main.preserved ext,h.plain.more ext,TemporalBrand.keeps ext h.start,
    TemporalBrand.keeps ext h.equals,TemporalBrand.keeps ext h.withTime,
    TemporalBrand.keeps ext h.hours,h.callable⟩

open TemporalInvalid.Example (box)
open TemporalBuiltin.Example (owner)

def initial : Env := ⟨{ TemporalInvalid.Example.realm with
  calls := fun i => i == 3 || i == 5 || i == 7 || i == 9 || i == 10 || i == 11 || i == 12 },
  8,9,10,11,12⟩

def prototype : Object :=
  ((((box "round" 5).put (key "startOfDay") (.data (.object 9) true false true)).put
    (key "equals") (.data (.object 10) true false true)).put
    (key "withPlainTime") (.data (.object 11) true false true)).put
    (key "hoursInDay") (.accessor (some 12) none false true)

def world : World Unit :=
  ⟨⟨[box "ZonedDateTime" 3,{}, {},owner 4,prototype,{},box "constructor" 7,{},
    {prototype := some 1},{},{},{},{}],()⟩,fun _ => none,0⟩

theorem possible : Home initial world :=
  ⟨⟨⟨box _ _,rfl,rfl⟩,⟨owner 4,rfl,rfl⟩,
    ⟨prototype,rfl,rfl⟩,rfl,⟨box "constructor" 7,rfl,rfl⟩⟩,
    ⟨⟨{},rfl,rfl,fun _ => rfl⟩,⟨{prototype := some 1},rfl,rfl,fun _ => rfl⟩⟩,
    ⟨prototype,rfl,rfl⟩,⟨prototype,rfl,rfl⟩,⟨prototype,rfl,rfl⟩,
    ⟨prototype,rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl⟩

def Reads (w : World S) (i : ObjectId) (name : String) (f : ObjectId) :=
  ∀ call, Get call w.heap i (key name) (.object i) 2 (.normal (.object f),w.heap)

theorem reads {name : String} (ready : Ready e.base w .zonedDateTime i)
    (slot : ValueSlot w.heap e.proto name fn) : Reads w i name fn := by
  obtain ⟨_,_,_,_,receiver⟩ := ready
  obtain ⟨_,proto,own⟩ := slot
  exact fun _ => ⟨_,Search.parent receiver rfl rfl (.own proto own),Objects.Read.data⟩

def Hours (e : Env) (w : World S) (i : ObjectId) :=
  ∀ call, Get call w.heap i (key "hoursInDay") (.object i) 2 (call e.hours (.object i) [] w.heap)

theorem getter (ready : Ready e.base w .zonedDateTime i) (h : Home e w) :
    Hours e w i := by
  obtain ⟨_,_,_,_,receiver⟩ := ready
  obtain ⟨_,proto,own⟩ := h.hours
  exact fun _ => ⟨_,Search.parent receiver rfl rfl (.own proto own),Objects.Read.getter⟩

def point (x : Receiver) (p : Local) : Point := ⟨.zonedUTC x.epoch,zoneNS p.key⟩

theorem pointValid (h : Located x p) : (point x p).payload.valid = true :=
  (instant_iff _).mpr h.epoch

def Entered (w : World S) (i : ObjectId) :=
  ∀ args, TemporalInvalid.Enters site w i args

theorem entered (ready : Ready r w .zonedDateTime i) : Entered w i :=
  fun args => TemporalInvalid.enters ready args

end JsProof.Test262.TemporalDayEdge
