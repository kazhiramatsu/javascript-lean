import Test262TemporalCalendarMismatchCopy

/-!
In differences, the calendar check precedes the options continuation.
Unequal slots produce the same fresh RangeError for every continuation.
This holds even when the date coordinates or epoch nanoseconds agree.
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

def gate (r : Realm) (w : World S) (ids : Slots) (i k : ObjectId)
    (next : World S → Outcome S V) : Option (Outcome S V) :=
  match ids i,ids k with
  | some a,some b =>
    if a = b then some (next w) else
      let (thrown,t) := TemporalInvalid.raiseRange r w
      some (thrown,t.heap)
  | _,_ => none

structure Rejected (strict : Bool) (r : Realm) (s : Site) (w : World S) (ids : Slots)
    (i j : ObjectId) (x y : Entry) (t : World S) : Prop where
  target : TemporalBuiltin.Resolved strict w.heap r.root r.fn s.target
  callable : r.calls r.fn = true
  member : MemberLookup r s w i
  invoked : Enters s w i [.object j]
  distinct : i ≠ j
  conversion : ∃ k u, Copied r w ids j y k u ∧
    Stored r u (attach ids k y.calendar) i x ∧
    (∀ next, gate r u (attach ids k y.calendar) i k next =
      some (.throwValue (.object u.heap.nodes.length),t.heap)) ∧
    TemporalInvalid.Caught r u t ∧
    Stored r t (attach ids k y.calendar) i x ∧ Stored r t (attach ids k y.calendar) j y

variable {S : Type} {w t z : World S} {r : Realm} {h : Host}
  {i j k : ObjectId} {ids : Slots} {x y : Entry} {f : Family}
variable {s : Site}

theorem different (a : Stored r w ids i x) (b : Stored r w ids j y)
    (ne : x.calendar ≠ y.calendar) : i ≠ j := by
  intro eq
  subst j
  exact ne (Option.some.inj (a.calendar.symm.trans b.calendar))

theorem rejected (strict : Bool) (live : Live r s w)
    (proto : s.op.proto = true) (a : Stored r w ids i x) (b : Stored r w ids j y)
    (xf : x.family = s.family) (yf : y.family = s.family) (family : supported s.family = true)
    (ne : x.calendar ≠ y.calendar) :
    ∃ t, Rejected strict r s w ids i j x y t ∧ w.extendsHeap t := by
  have ready : Ready r w s.family i := xf ▸ a.ready
  have valid : supported y.family = true := by rw [yf]; exact family
  obtain ⟨k,u,copied,wu⟩ := copy b valid
  have left := copied.keeps a
  have right := copied.copy
  obtain ⟨t,caught,ut⟩ := TemporalInvalid.caught (live.preserved wu)
  refine ⟨_,⟨live.resolved strict,live.callable,TemporalInvalid.Ready.method ready live proto,
    TemporalInvalid.enters ready _,different a b ne,
    ⟨k,u,copied,left,?_,caught,left.keep ut,(copied.keeps b).keep ut⟩⟩,World.append wu ut⟩
  intro next
  obtain ⟨_,out,_,_,_,_⟩ := caught
  unfold TemporalInvalid.raiseRange at out
  cases out
  rw [gate,left.calendar,right.calendar]
  exact ite_eq_right ne

end JsProof.Test262.TemporalCalendarMismatch
