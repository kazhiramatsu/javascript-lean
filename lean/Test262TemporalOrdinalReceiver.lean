import Test262TemporalOrdinalCheck

/-!
Allocate an ordinary input bag without hour or minute properties.
Calendar, timeZone and date fields are read through ordinary Get.
The receiver has its own calendar slot and the exact midnight payload.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1900000
set_option maxRecDepth 26000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalOrdinal
open Objects Objects.Temporal Objects.Temporal.Civil
open TemporalMerge (Params Calendars OptionAt)
open TemporalBoundary (Host Live Span)
open TemporalDay (Extension same grow Initialized)
open GeneratorMeta (key V str)
open Civil.Shift (Amount)
open Values (Text)

open TemporalTypes (Atom Part)
open GeneratorMeta (ascii)
open TemporalMerge (Prepared prepare put)
variable {S : Type} {r : Host} {p : Program} {v : DateValue} {d : Amount}
  {w t u : World S} {i j : ObjectId} {a : Calendars} {strict : Bool}

def bag (p : Program) : Part → Option Atom
  | .calendar => some (.text (ascii p.params.system.name))
  | .timeZone => if p.params.kind = .zoned then some (.text (ascii "UTC")) else none
  | k => TemporalMerge.property p.toInput.fields k

structure Holds (r : Host) (p : Program) (v : DateValue) (w : World S) (a : Calendars)
    (i : ObjectId) : Prop where
  node : w.heap.node i = some {prototype := some (r.prototype p.params.kind.family)}
  slot : w.internal i = some (payload p.params v)
  brand : w.slots i p.params.kind.family
  calendar : a i = some p.params.system

theorem Holds.keep (h : Holds r p v w a i) (ex : w.extendsHeap t) : Holds r p v t a i := by
  obtain ⟨node,slot⟩ := ex.2 _ _ h.node
  refine ⟨node,slot.trans h.slot,?_,h.calendar⟩
  rw [World.slots,slot,h.slot]
  exact decide_eq_true (family p.params v)

structure Opened (strict : Bool) (r : Host) (p : Program) (v : DateValue) (w : World S)
    (a : Calendars) (i : ObjectId) (t : World S) : Prop where
  method : TemporalBuiltin.Resolved strict w.heap r.root r.factory p.params.factory
  args : ∃ b u, Prepared r.base w (bag p) b u ∧
    u.create r.prototype (payload p.params v) = some (i,t) ∧
    World.Created u r.prototype (payload p.params v) i t
  complete : (p.toInput.fields.prepare p.params.system.eras p.params.kind).incomplete
    p.params.system.eras p.params.kind = false
  input : Resolved (p.toInput.fields.prepare p.params.system.eras p.params.kind)
    p.params.system p.params.kind v
  inverse : namedDay p.params v = some (v.place.month,v.place.day) ∧
    v.place.year = p.year ∧ v.place.month = p.month ∧ v.place.day = 1
  stored : Holds r p v t (put a i p.params.system) i
  kept : w.extendsHeap t

theorem opened (strict : Bool) (live : Live r p.params w) (h : Facts p v d) (a : Calendars) :
    ∃ i t, Opened strict r p v w a i t := by
  obtain ⟨b,u,prep⟩ := prepare live.fields.live.clean (bag p)
  obtain ⟨i,t,make,new⟩ := World.created u r.prototype h.valid
  obtain ⟨complete,value⟩ := created h.built
  have ⟨_,_,node,slot,brand,_,kept⟩ := new
  rw [family] at node brand
  exact ⟨i,t,live.fields.live.lookup strict,⟨b,u,prep,make,new⟩,complete,value,recovered h,
    ⟨node,slot,brand,ite_eq_left rfl⟩,World.append prep.kept kept⟩

end JsProof.Test262.TemporalOrdinal
