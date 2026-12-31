import ObjectTemporalCivilRead
import ObjectIntlLunarMonthCivil

/-!
Temporal.PlainDate.from with a one-based in-range ordinal month. Constrain
the requested day to that month, retain the ISO epoch day when switching to
ISO, and recover the civil view by calendar lookup on UTC milliseconds.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.LunarCompare
open Temporal.Civil
open Values (Text Number)
open Options (ascii)
open NumberSpan (Item)

def input (y : Int) (m d w : Nat) : Fields :=
  {year := some y,month := some m,day := some (min d w)}

def construct (s : System) (y : Int) (m d : Nat) : Option DateValue := do
  let z ← s.plan y
  let w ← Temporal.CalendarMonth.width z.widths (m - 1)
  (input y m d w).build s .date

def utc (v : DateValue) : Int :=
  (v.place.date v.calendarYear).epochDays * Dates.dayMs

def atUTC (s : System) (y ms : Int) : Option View := do
  let z ← s.plan y
  let (m,d) ← z.atDay (ms / Dates.dayMs)
  return (Place.mk y m d).view s .date z

structure Converted (s : System) (y : Int) (m d : Nat) (v : DateValue) : Prop where
  built : ∃ w, Temporal.CalendarMonth.width v.calendarYear.widths (m-1) = some w ∧
    v.place.day = min d w ∧ Resolved (input y m d w) s .date v
  sameYear : v.place.year = y
  sameMonth : v.place.month = m
  midnight : utc v / Dates.dayMs = v.calendarYear.local m v.place.day
  decoded : atUTC s y (utc v) = some (v.read s .date)

theorem converted {s y m d v} (ok : construct s y m d = some v) :
    Converted s y m d v := by
  unfold construct at ok
  cases hs : s.plan y with
  | none => rw [hs] at ok; contradiction
  | some z =>
    rw [hs] at ok
    change (Temporal.CalendarMonth.width z.widths (m - 1) >>= fun w =>
      (input y m d w).build s .date) = some v at ok
    cases hw : Temporal.CalendarMonth.width z.widths (m - 1) with
    | none => rw [hw] at ok; contradiction
    | some w =>
      rw [hw] at ok
      have h := resolve (show (input y m d w).build s .date = some v from ok)
      have hy : y = v.place.year := Option.some.inj h.year
      have hm : m = v.place.month := Option.some.inj h.ordinal
      have hd : min d w = v.place.day := Option.some.inj h.day
      have hz := h.provider
      rw [←hy,hs] at hz
      cases Option.some.inj hz
      have back : utc v / Dates.dayMs = (v.place.date v.calendarYear).epochDays :=
        Int.mul_ediv_cancel _ (show Dates.dayMs ≠ 0 by decide)
      refine ⟨⟨w,hw,hd.symm,h⟩,hy.symm,hm.symm,?_,?_⟩
      · rw [back, hm]
        exact Option.some.inj h.projection.localDay
      · rw [hy]
        unfold atUTC
        rw [back]
        exact h.read.1

end JsProof.Objects.Intl.LunarCompare
