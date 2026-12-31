import ObjectIntlTemporalZoneRender
import Test262IntlTemporalEraConstruct

/-!
Literal constructors with default missing arguments for partial dates.
Resolve the calendar at the actual argument position before constructing
a slot and applying the ordinary Temporal-aware conversion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlTemporalZone
open Values (Text Number)
open Objects


open Intl.TemporalZone
open Intl.DatePlain (Shape)
open Intl.Options (ascii)
open Intl.NumberSpan (Item Origin)
open IntlTemporalEra (Form)

open TemporalConstruct (Input Literal)
open IntlTemporalEra (Proto Slot preserved calendarIndex)
open Temporal (World)
open Intl.TemporalStyle (calendar partialCalendar)

def args (s : Shape) (b : Bool) : List Literal :=
  let d := date s b
  let t := time s b
  let three : List Literal := [.integer d.year,.integer d.month,.integer d.day]
  let clockArgs : List Literal := [.integer t.hour,.integer t.minute,.integer t.second,
    .integer t.millisecond,.integer t.microsecond,.integer t.nanosecond]
  match s with
  | .date => three
  | .dateTime => three ++ clockArgs
  | .time => clockArgs
  | .yearMonth => [.integer d.year,.integer d.month,.text (calendar s)]
  | .monthDay => [.integer d.month,.integer d.day,.text (calendar s)]

def input (s : Shape) (b : Bool) : Input :=
  ⟨s.family,(args s b).map fun t => match t with
    | .text _ => .missing
    | v => v⟩

def selectedCalendar (s : Shape) (b : Bool) :=
  match (calendarIndex (.plain s)).bind (TemporalConstruct.atIndex (args s b)) with
  | none => some (ascii "iso8601")
  | some (.text v) => some v
  | _ => none

theorem valid (s b) : (input s b).Valid (value s b) := by
  apply TemporalConstruct.valid
  cases s <;> cases b <;> kernel_rfl

theorem exactArgs (s b) : ∀ x ∈ args s b, x.Exact := by
  apply TemporalConstruct.exact_args
  cases s <;> cases b <;> kernel_rfl

theorem calendarValid (s b) :
    selectedCalendar s b = some (calendar s) ∧ Temporal.CalendarId.known (calendar s) = true ∧
    (partialCalendar s = true → calendar s = ascii "gregory") := by
  cases s <;> cases b <;> exact ⟨rfl,by kernel_rfl,by decide +kernel⟩

def Built (s : Shape) (b : Bool) := ∀ (proto : Proto) (w : World Unit), ∃ i t,
  w.Created proto (value s b) i t ∧ Slot (.plain s) t i ∧
  ∀ ops, Intl.DateKind.Converted t.slots ops t.heap (.object i) (.object i) t.heap

theorem built (s b) : Built s b := by
  intro proto w
  obtain ⟨i,t,_,fresh⟩ := World.created w proto (slots s b).1
  have live : Slot (.plain s) t i := ⟨_,fresh.2.2.2.1,(slots s b).2.1⟩
  exact ⟨i,t,fresh,live,preserved live⟩

end JsProof.Test262.IntlTemporalZone
