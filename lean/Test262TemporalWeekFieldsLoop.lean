import Test262TemporalWeekFieldsGetter
import Test262TemporalTypesArray
import Test262TemporalStringPrecisionCall

/-!
A const binding per iteration supplies the calendar argument. Use the
stored slot of the fresh receiver for assertion dispatch. The two getters
share the same theorem about the Year-Week record.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalWeekFields
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V ascii key)
open TemporalAccessor (Realm Site Live)
open TemporalCalendarMismatch (Entry Loaded Stored Made readCalendar loaded represented make
  attach canonical)
open CalendarId (Host)
open TemporalLex (Reader take word string)
open Assign (bind_some_iff)
open GeneratorMeta (guarded)
open TemporalStringPrecision (Bound bound)
open TemporalTypes (Available)
open IntrinsicOwn (Reads)
open Assign (indexKey lengthKey)

abbrev CalendarSlots := TemporalCalendarMismatch.Slots

structure Body where
  site : Site
  args : List Literal
  deriving Lean.ToExpr

def Body.input (b : Body) (id : Text) : Input :=
  ⟨b.site.family,b.args ++ [.text id]⟩

def verify (b : Body) (id : Text) : Option Unit := do
  let x ← readCalendar (b.input id)
  guard (x.calendar = id)
  guard ((id == ascii "iso8601") = false)
  let _ ← localDate x.payload
  guard (b.site.field = "weekOfYear" ∨ b.site.field = "yearOfWeek")
  return ()

def checked (b : Body) (id : Text) : Bool := (verify b id).isSome

structure Valid (b : Body) (id : Text) (x : Entry) : Prop where
  loaded : Loaded (b.input id) x
  selected : x.calendar = id
  nonISO : (id == ascii "iso8601") = false
  reading : project x.payload id b.site.field = some .undef

theorem allowed {p : Prop} [Decidable p] {u : Unit} (hit : guard p = some u) : p := by
  by_cases h : p
  · exact h
  rw [guard,ite_eq_right_iff.mpr (fun yes => (h yes).elim)] at hit
  cases hit

theorem valid {b id} (ok : checked b id = true) : ∃ x, Valid b id x := by
  unfold checked at ok
  cases test : verify b id with
  | none => rw [test] at ok; cases ok
  | some u =>
    obtain ⟨x,read,rest⟩ := bind_some_iff.mp test
    obtain ⟨_,eq,rest⟩ := bind_some_iff.mp rest
    obtain ⟨_,iso,rest⟩ := bind_some_iff.mp rest
    obtain ⟨d,date,rest⟩ := bind_some_iff.mp rest
    obtain ⟨_,choice,_⟩ := bind_some_iff.mp rest
    have ready := loaded read
    have same : x.calendar = id := allowed eq
    have cal := ready.canonical
    rw [same] at cal
    have pair := both date cal (allowed iso)
    refine ⟨x,ready,same,allowed iso,?_⟩
    cases allowed choice with
    | inl week => rw [week]; exact pair.1
    | inr year => rw [year]; exact pair.2

variable {S : Type} {w t z : World S} {r : Realm} {b : Body} {id : Text}
  {h : Host} {ap : ObjectId} {ids : CalendarSlots}

structure Step (h : Host) (strict : Bool) (r : Realm) (ap : ObjectId) (b : Body)
    (id : Text) (w : World S) (ids : CalendarSlots) (i : ObjectId) (t : World S) : Prop where
  enabled : h.has id = true
  lexical : Bound strict "calendar" (.primitive (.text id))
  constructor : TemporalAccessor.Lookup strict r w (.construct (b.input id))
  fresh : ∃ x, Valid b id x ∧ Made (allocation r ap) w ids x i t
  assertion : Obtained r b.site (attach ids i id) t i .undef

theorem step (enabled : h.has id = true) (strict : Bool) (live : Live r b.site w)
    (ok : checked b id = true) (ap : ObjectId) (ids : CalendarSlots) :
    ∃ i t, Step h strict r ap b id w ids i t ∧ w.extendsHeap t := by
  obtain ⟨x,test⟩ := valid ok
  obtain ⟨i,t,act,ext⟩ := make (x := x) (allocation r ap) w ids test.loaded.valid
  refine ⟨i,t,⟨enabled,bound _ _ _,live.lookup _ _ rfl,⟨x,test,act⟩,?_⟩,ext⟩
  refine obtained (live.later ext) act.creation test.loaded.family ?_ test.reading
  rw [attach,ite_eq_left rfl]

end JsProof.Test262.TemporalWeekFields
