import ObjectTemporalCivilShift
import ObjectTemporalOptions
import ObjectArraySortOrder

/-!
Intl Era and MonthCode §4.1.17. A year trial compares the original
month code before constraining a missing leap month. A month trial
then uses ordinal months. Both comparisons still use the original day.
An unavailable year cannot certify a crossing.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1700000
set_option maxRecDepth 22000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.Civil.Difference
open Shift (Amount Valid target Chosen sourceCode)
open Options (Measure)
open CalendarYear (Kind)

def epoch (a : DateValue) := a.calendarYear.local a.place.month a.place.day

def backwards (a b : DateValue) := decide (epoch b < epoch a)

def beyond {α : Type} [LT α] [DecidableLT α] (back : Bool) (x y : α) :=
  if back then decide (x < y) else decide (y < x)

-- Month codes contain only ASCII digits and the letters M and L.
-- Each character therefore occupies exactly one UTF-16 code unit.
def codeUnits (v : DateValue) := (bytes (sourceCode v).text).map Char.toNat

def byCode (a b : DateValue) (years : Int) : Bool :=
  let y := a.place.year + years
  if y ≠ b.place.year then beyond (backwards a b) y b.place.year
  else
    let x := codeUnits a
    let z := codeUnits b
    if x ≠ z then
      if backwards a b then !ArraySort.lex z x else !ArraySort.lex x z
    else beyond (backwards a b) a.place.day b.place.day

def byOrdinal (a b : DateValue) (x : Shift.Target) : Bool :=
  if x.slot.year ≠ b.place.year then beyond (backwards a b) x.slot.year b.place.year
  else
    let m := x.slot.index.toNat + 1
    if m ≠ b.place.month then beyond (backwards a b) m b.place.month
    else beyond (backwards a b) a.place.day b.place.day

def trial (y m : Int) : Amount := {years:=y,months:=m}

def surpasses (s : System) (a b : DateValue) (y m : Int) : Option Bool := do
  if byCode a b y then return true
  let x ← target s a (trial y m)
  return byOrdinal a b x

inductive Compared (s : System) (a b : DateValue) (y m : Int) : Bool → Prop where
  | past (code : byCode a b y) : Compared s a b y m true
  | ordinal {x : Shift.Target} (code : byCode a b y = false)
      (month : Chosen s a (trial y m) x) : Compared s a b y m (byOrdinal a b x)

theorem compared {s : System} {a b : DateValue} {y m : Int} {out : Bool}
    (ok : surpasses s a b y m = some out) : Compared s a b y m out := by
  unfold surpasses at ok
  split at ok
  · next crossed =>
    cases ok
    exact .past crossed
  · next within =>
    obtain ⟨x,choice,ok⟩ := Shift.unpack ok
    cases ok
    exact .ordinal (Bool.eq_false_iff.mpr within) (Shift.chosen choice)

end JsProof.Objects.Temporal.Civil.Difference
