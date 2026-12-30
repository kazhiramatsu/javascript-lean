import Test262TemporalCalendarMismatchIdentity

/-!
Keep calendar identifiers in an explicit slot map indexed by the
same identity as the ordinary Temporal payload. Allocation preserves
both components for each previously live object.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalCalendarMismatch
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V ascii key)
open TemporalInvalid (Realm Site Live Ready Enters MemberLookup)
open TemporalBuiltin (Bound bound)
open TemporalFuture (calendarIndex)
open CalendarId (Host)
open TemporalLex (Reader take word string)
open Assign (bind_some_iff)
open GeneratorMeta (guarded)

abbrev Slots := ObjectId → Option Text

def attach (ids : Slots) (i : ObjectId) (cal : Text) : Slots :=
  fun j => if j = i then some cal else ids j

structure Stored (r : Realm) (w : World S) (ids : Slots) (i : ObjectId) (x : Entry) : Prop where
  ready : Ready r w x.family i
  coordinate : w.internal i = some x.payload
  calendar : ids i = some x.calendar

structure Made (r : Realm) (w : World S) (ids : Slots) (x : Entry) (i : ObjectId)
    (t : World S) : Prop where
  actual : w.create r.prototype x.payload = some (i,t)
  creation : w.Created r.prototype x.payload i t
  stored : Stored r t (attach ids i x.calendar) i x
  frame : ∀ j o, w.heap.node j = some o → attach ids i x.calendar j = ids j

variable {S : Type} {w t z : World S} {r : Realm} {h : Host}
  {i j k : ObjectId} {ids : Slots} {x y : Entry} {f : Family}

theorem make (r : Realm) (w : World S) (ids : Slots) (ok : x.payload.valid = true) :
    ∃ i t, Made r w ids x i t ∧ w.extendsHeap t := by
  obtain ⟨i,t,actual,created⟩ := World.created w r.prototype ok
  have fresh := created.2.1
  have node := created.2.2.1
  have slot := created.2.2.2.1
  have ext := created.2.2.2.2.2.2
  refine ⟨i,t,⟨actual,created,⟨⟨_,slot,rfl,ok,node⟩,slot,?_⟩,?_⟩,ext⟩
  · rw [attach,ite_eq_left rfl]
  intro j o hit
  have ne : j ≠ i := by
    intro eq
    rw [eq,fresh] at hit
    cases hit
  rw [attach,ite_eq_right ne]

theorem Stored.keep (s : Stored r w ids i x) (ext : w.extendsHeap t) :
    Stored r t ids i x := by
  obtain ⟨_,_,_,_,node⟩ := s.ready
  exact ⟨s.ready.preserved ext,(ext.2 _ _ node).2.trans s.coordinate,s.calendar⟩

theorem Stored.later (s : Stored r w ids i x) (a : Made r w ids y j t) :
    i ≠ j ∧ Stored r t (attach ids j y.calendar) i x := by
  obtain ⟨_,_,_,_,node⟩ := s.ready
  have ne : i ≠ j := by
    intro eq
    rw [eq,a.creation.2.1] at node
    cases node
  have more := s.keep a.creation.2.2.2.2.2.2
  exact ⟨ne,more.ready,more.coordinate,(a.frame _ _ node).trans s.calendar⟩

theorem Stored.valid (s : Stored r w ids i x) : x.payload.valid = true := by
  obtain ⟨v,slot,_,ok,_⟩ := s.ready
  cases Option.some.inj (s.coordinate.symm.trans slot)
  exact ok

end JsProof.Test262.TemporalCalendarMismatch
