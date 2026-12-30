import Test262TemporalZoneTypesCase

/-!
Track both local error constructors and the separate Duration constructor
used to prepare the object-valued samples. Resolution may target either
a method or the ZonedDateTime constructor itself.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalZoneTypes
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalRelativeReject (Method)
open TemporalInvalid (Realm Site Ready)
open TemporalTypes (TypeErrorInfo Fault errors Part)
open TemporalCalendar (Sample Row Cell)
open TemporalZoneWrong (Bad failure checkRows)
open TemporalRound (Point Held Created)
open TemporalBuiltin (ValueSlot PrototypeSlot Resolved)
open GeneratorMeta (V key ascii)
variable {S : Type} {w u t z : World S} {i j k fn : ObjectId} {r : Realm}
  {te : TypeErrorInfo} {p : Program} {b : Entry} {d strict : Bool} {v : V}

def Entry.base (b : Entry) (r : Realm) :=
  if b.proto then r.prototype b.family else r.ctor

def Entry.callee (b : Entry) (r : Realm) :=
  if b = .constructZoned then r.ctor else r.fn

structure Live (r : Realm) (te : TypeErrorInfo) (fn : ObjectId) (b : Entry) (w : World S) : Prop where
  ctor : ValueSlot w.heap r.root b.family.name r.ctor
  parent : PrototypeSlot w.heap r.ctor (r.prototype b.family)
  slot : b ≠ .constructZoned → ValueSlot w.heap (b.base r) b.name r.fn
  callable : r.calls r.fn = true
  construct : r.calls r.ctor = true
  range : ValueSlot w.heap r.rangeProto "constructor" r.rangeCtor
  type : ValueSlot w.heap te.proto "constructor" te.ctor
  apart : te.ctor ≠ r.rangeCtor
  root : w.heap.node r.objectProto = some {}
  pristine : TemporalPrecision.Pristine r fn w
  duration : ∃ id, ValueSlot w.heap r.root "Duration" id ∧ r.calls id = true ∧
    PrototypeSlot w.heap id (r.prototype .duration)
  noZone : ∃ o, w.heap.node (r.prototype .duration) = some o ∧ o.prototype = some r.objectProto ∧
    o.own (key "timeZone") = none

theorem Live.keep (h : Live r te fn b w) (e : w.extendsHeap t) : Live r te fn b t := by
  obtain ⟨id,d,c,p⟩ := h.duration
  obtain ⟨o,node,ok⟩ := h.noZone
  exact ⟨TemporalBrand.keeps e h.ctor,TemporalBrand.keeps e h.parent,
    fun ne => TemporalBrand.keeps e (h.slot ne),h.callable,h.construct,TemporalBrand.keeps e h.range,
    TemporalBrand.keeps e h.type,h.apart,(e.2 _ _ h.root).1,h.pristine.more e,
    ⟨id,TemporalBrand.keeps e d,c,TemporalBrand.keeps e p⟩,o,(e.2 _ _ node).1,ok⟩

theorem Live.clean (h : Live r te fn b w) : TemporalTypes.Clean r w :=
  ⟨{},h.root,rfl,fun _ => rfl⟩

theorem Live.resolve (h : Live r te fn b w) (strict : Bool) :
    Resolved strict w.heap r.root (b.callee r) b.target ∧ r.calls (b.callee r) = true := by
  unfold Entry.callee Entry.target
  by_cases eq : b = .constructZoned
  · rw [ite_eq_left eq,ite_eq_left eq]
    exact ⟨TemporalBuiltin.resolved strict (.ctor h.ctor),h.construct⟩
  rw [ite_eq_right eq,ite_eq_right eq]
  have slot := h.slot eq
  refine ⟨TemporalBuiltin.resolved strict ?_,h.callable⟩
  unfold Entry.base at slot
  cases e : b.proto with
  | true => rw [e] at slot; exact .member h.ctor h.parent slot
  | false => rw [e] at slot; exact .method h.ctor slot

theorem Live.relative {m : Method} (h : Live r te fn (.relative m) w) :
    TemporalRelativeReject.Home r fn (TemporalRelativeZone.action m) w := by
  have slot := h.slot (by intro eq;cases eq)
  cases m <;>
    exact ⟨⟨h.ctor,h.parent,slot,h.callable,h.range⟩,h.pristine,h.clean,h.construct⟩

theorem Live.caught (h : Live r te fn b w) (f : Fault) :
    ∃ t, TemporalTypes.Caught r te w t f ∧ w.extendsHeap t := by
  obtain ⟨fresh,node,slot,more⟩ := World.push_state w (TemporalInvalid.rangeObject (errors r te f)) none
  have next := h.keep more
  have hit : ValueSlot (w.push (TemporalInvalid.rangeObject (errors r te f)) none).heap
      (errors r te f).rangeProto "constructor" (errors r te f).rangeCtor := by
    cases f with
    | type => exact next.type
    | range => exact next.range
  obtain ⟨_,base,own⟩ := hit
  exact ⟨_,⟨_,rfl,fresh,node,slot,fun _ =>
    ⟨_,Search.parent node rfl rfl (.own base own),Objects.Read.data⟩⟩,more⟩

end JsProof.Test262.TemporalZoneTypes
