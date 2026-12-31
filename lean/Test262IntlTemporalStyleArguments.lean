import Test262IntlTemporalEraValues
import ObjectIntlTemporalStylePayload

/-!
Read all components from the same slot validated by the constructor.
The two partial dates retain their explicit Gregorian reference fields.
No external hooks are reachable in the literal argument evaluations.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlTemporalStyle
open Values (Text Number)
open Objects


open Intl.TemporalStyle
open Intl.DatePlain (Shape)
open Intl.Options (ascii)

open TemporalConstruct (Input Literal)
open IntlTemporalEra (Proto Slot preserved calendarIndex)
open Temporal (World)

def dateArgs (s : Shape) : List Literal :=
  [.integer (day s).year,.integer (day s).month,.integer (day s).day]

def timeArgs (s : Shape) : List Literal :=
  let t := clock s
  [.integer t.hour,.integer t.minute,.integer t.second,
   .integer t.millisecond,.integer t.microsecond,.integer t.nanosecond]

def args (s : Shape) : List Literal :=
  let d := day s
  match s with
  | .date => dateArgs s
  | .dateTime => dateArgs s ++ timeArgs s
  | .time => timeArgs s
  | .yearMonth => [.integer d.year,.integer d.month,.text (calendar s),.integer d.day]
  | .monthDay => [.integer d.month,.integer d.day,.text (calendar s),.integer d.year]

def input (s : Shape) : Input :=
  ⟨s.family,(args s).map fun t => match t with
    | .text _ => .missing
    | v => v⟩

def selectedCalendar (s : Shape) :=
  match (calendarIndex (.plain s)).bind (TemporalConstruct.atIndex (args s)) with
  | none => some (ascii "iso8601")
  | some (.text v) => some v
  | _ => none

theorem valid (s : Shape) : (input s).Valid (value s) := by
  apply TemporalConstruct.valid
  cases s <;> kernel_rfl

theorem exactArgs (s : Shape) : ∀ x ∈ args s, x.Exact := by
  apply TemporalConstruct.exact_args
  cases s <;> kernel_rfl

theorem calendarValid (s) :
    selectedCalendar s = some (calendar s) ∧ Temporal.CalendarId.known (calendar s) = true ∧
    (partialCalendar s = true → calendar s = ascii "gregory") := by
  cases s <;> exact ⟨rfl,by kernel_rfl,by decide +kernel⟩

def Built (s : Shape) := ∀ (proto : Proto) (w : World Unit), ∃ i t,
  w.Created proto (value s) i t ∧ Slot (.plain s) t i ∧
  ∀ ops, Intl.DateKind.Converted t.slots ops t.heap (.object i) (.object i) t.heap

theorem built (s) : Built s := by
  intro proto w
  obtain ⟨i,t,_,fresh⟩ := World.created w proto (slots s).1
  have live : Slot (.plain s) t i := ⟨_,fresh.2.2.2.1,(slots s).2.1⟩
  exact ⟨i,t,fresh,live,preserved live⟩

end JsProof.Test262.IntlTemporalStyle
