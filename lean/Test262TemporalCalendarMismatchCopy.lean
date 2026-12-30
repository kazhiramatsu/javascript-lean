import Test262TemporalOptionsObject
import Test262TemporalCalendarMismatchSlots

/-!
ToTemporalDate, ToTemporalYearMonth and ToTemporalZonedDateTime
copy an already branded operand. Even with no user options, read the
built-in conversion defaults from a fresh null-prototype object. This
happens before the separate difference options would be requested.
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

open Objects.Temporal.Options (Field)
open TemporalOptions (fieldKey)

def groups : Family → List Field
  | .zonedDateTime => [.disambiguation,.offset,.overflow]
  | _ => [.overflow]

inductive Missing (w : World S) (i : ObjectId) : List Field → Prop where
  | nil : Missing w i []
  | next :
      (∀ calls, Get calls w.heap i (fieldKey a) (.object i) 2 (.normal .undef,w.heap)) →
      Missing w i rest → Missing w i (a::rest)

def supported (f : Family) : Bool :=
  decide (f = .date ∨ f = .yearMonth ∨ f = .zonedDateTime)

structure Copied (r : Realm) (w : World S) (ids : Slots) (i : ObjectId)
    (x : Entry) (j : ObjectId) (t : World S) : Prop where
  original : Stored r w ids i x
  family : supported x.family = true
  omitted : ∃ a u, a = w.heap.nodes.length ∧ u = w.push {} none ∧
    u.heap.node a = some {} ∧ Missing u a (groups x.family) ∧
    Made r u ids x j t
  fresh : w.heap.node j = none
  different : i ≠ j
  copy : Stored r t (attach ids j x.calendar) j x

variable {S : Type} {w t z : World S} {r : Realm} {h : Host}
  {i j k : ObjectId} {ids : Slots} {x y : Entry} {f : Family}

theorem empty (node : w.heap.node i = some {}) (xs : List Field) : Missing w i xs := by
  induction xs with
  | nil => exact .nil
  | cons a tail ih => exact .next (fun _ => ⟨_,Search.missing node rfl rfl,Objects.Read.absent⟩) ih

theorem copy (old : Stored r w ids i x) (family : supported x.family = true) :
    ∃ j t, Copied r w ids i x j t ∧ w.extendsHeap t := by
  obtain ⟨_,node,_,wu⟩ := World.push_state w {} none
  obtain ⟨j,t,made,ut⟩ := make r (w.push {} none) ids old.valid
  have fresh : w.heap.node j = none := by
    cases hit : w.heap.node j with
    | none => rfl
    | some v =>
      have contradiction := (wu.2 _ _ hit).1
      rw [made.creation.2.1] at contradiction
      cases contradiction
  have ne := ((old.keep wu).later made).1
  exact ⟨_,_,⟨old,family,⟨_,_,rfl,rfl,node,empty node _,made⟩,
    fresh,ne,made.stored⟩,World.append wu ut⟩

theorem Copied.keeps (a : Copied r w ids j y k t) (s : Stored r w ids i x) :
    Stored r t (attach ids k y.calendar) i x := by
  obtain ⟨_,_,_,rfl,_,_,made⟩ := a.omitted
  exact ((s.keep (World.push_preserves w {} none)).later made).2

end JsProof.Test262.TemporalCalendarMismatch
