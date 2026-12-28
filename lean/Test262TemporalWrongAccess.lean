import Test262TemporalNumeric

/-!
The first non-calendar field of each ISO property bag is a getter on
the matching prototype. It requires a real Temporal internal slot. A
constructor or an empty object has no such fields. Zoned conversion
must stop at the required timeZone, strictly before year.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 23000
namespace JsProof.Test262.TemporalWrong
open Objects Objects.Temporal
open TemporalInvalid (Site Realm Fixture Attempt Shared Ready)
open TemporalTypes (Fault Part Bag Global TypeErrorInfo)
open GeneratorMeta (V key ascii)
open Values (Text Datum Number)
open Like (Target Route)
open IntrinsicOwn (HasSlot)

variable {S : Type} {r : Realm} {w z u : World S} {e : TypeErrorInfo}
  {s : Site} {i j : ObjectId} {t : Target} {k : Part} {route : Route}

def owner : Target → Family
  | .date => .date
  | .time => .time
  | .dateTime => .dateTime
  | .monthDay => .monthDay
  | .yearMonth => .yearMonth
  | .zonedDateTime => .zonedDateTime

def first : Target → Part
  | .yearMonth => .month
  | .time => .hour
  | _ => .day

def leading (t : Target) : List Part := if t = .time then [] else [.calendar]

def order (t : Target) : List Part := TemporalTypes.order false (owner t)

theorem first_field (t : Target) :
    ∃ rest, order t = leading t ++ first t :: rest := by
  cases t <;> exact ⟨_,rfl⟩

def untilMissing (t : Target) :=
  if t = .zonedDateTime then (order t).takeWhile (fun k => decide (k ≠ .timeZone)) ++ [.timeZone]
  else order t

theorem zoned : untilMissing .zonedDateTime ++ [.year] = order .zonedDateTime := rfl

def Absent (w : World S) (i : ObjectId) (k : Part) :=
  ∃ fuel, Search w.heap i k.key fuel none

theorem searchKept {a : Key} {fuel : Nat} {hit : Option Found}
    (h : Search w.heap i a fuel hit) (ext : w.extendsHeap z) :
    Search z.heap i a fuel hit := by
  induction h with
  | own node own => exact .own (ext.2 _ _ node).1 own
  | missing node gone last => exact .missing (ext.2 _ _ node).1 gone last
  | parent node gone up _ ih => exact .parent (ext.2 _ _ node).1 gone up ih

theorem Absent.later (h : Absent w i k) (ext : w.extendsHeap z) : Absent z i k := by
  obtain ⟨_,hit⟩ := h
  exact ⟨_,searchKept hit ext⟩

inductive Reads (w : World S) (i : ObjectId) : List Part → Prop where
  | nil : Reads w i []
  | more {f fields fuel} :
      (∀ call, Get call w.heap i f.key (.object i) fuel (.normal .undef,w.heap)) →
      Reads w i fields → Reads w i (f::fields)

theorem reads (ks : List Part) (h : ∀ f, f ∈ ks → Absent w i f) : Reads w i ks := by
  induction ks with
  | nil => exact .nil
  | cons f fs ih =>
    obtain ⟨_,hit⟩ := h f (.head _)
    exact .more (fun _ => ⟨_,hit,Objects.Read.absent⟩) (ih fun k mem => h k (.tail _ mem))

structure Blank (w : World S) (i : ObjectId) : Prop where
  node : ∃ o, w.heap.node i = some o
  slot : w.internal i = none
  absent : ∀ k, Absent w i k

theorem Blank.later (h : Blank w i) (ext : w.extendsHeap z) : Blank z i := by
  obtain ⟨o,hit⟩ := h.node
  obtain ⟨found,slot⟩ := ext.2 _ _ hit
  exact ⟨⟨o,found⟩,slot.trans h.slot,fun k => (h.absent k).later ext⟩

theorem empty (data : TemporalTypes.Stored r [] i w) (clean : TemporalTypes.Clean r w) :
    Blank w i := by
  obtain ⟨o,node,last,absent⟩ := clean
  refine ⟨⟨_,data.1⟩,data.2,?_⟩
  intro k
  have own : (TemporalTypes.build r []).own k.key = none := rfl
  exact ⟨2,.parent data.1 own (TemporalTypes.parent _ _) (.missing node (absent k) last)⟩

end JsProof.Test262.TemporalWrong
