import ObjectTemporalRoundApply

/-!
Reconstruct the civil date for a UTC epoch coordinate.
The Gregorian 400-year mean only proposes a year. A conversion can
succeed solely after checking the date, the time and the round trip.
Year-month differences use the first day of each month.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
namespace JsProof.Objects.Temporal.Rounding
open Values (Text)
open Options (Measure Field ascii)

structure Civil where
  date : Date
  time : Time := {}
  deriving Repr, Lean.ToExpr

def Civil.epoch (a : Civil) := a.date.utc a.time

def proposeYear (day : Int) :=
  let y := 1970 + day * 400 / 146097
  if day < beforeYear y then y-1
  else if beforeYear (y+1) ≤ day then y+1 else y

def proposeMonth (year : Int) (day : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => if beforeMonth year (k+1) ≤ day then k+1 else proposeMonth year day k

def propose (ns : Int) : Civil :=
  let n := ns / nsPerDay
  let y := proposeYear n
  let offset := (n - beforeYear y).toNat
  let m := proposeMonth y offset 12
  let d := offset + 1 - beforeMonth y m
  ⟨⟨y,m,d⟩,clock ns⟩

def utc (ns : Int) : Option Civil :=
  let t := propose ns
  if t.date.dateTime t.time && decide (t.epoch = ns) then some t else none

theorem utc_exact {ns t} (ok : utc ns = some t) :
    t.date.dateTime t.time = true ∧ t.epoch = ns := by
  unfold utc at ok
  dsimp only at ok
  split at ok
  · next h =>
    cases ok
    obtain ⟨valid,x⟩ := Bool.and_eq_true_iff.mp h
    exact ⟨valid,of_decide_eq_true x⟩
  · cases ok

def civil : Payload → Option Civil
  | .date d => some {date := d}
  | .yearMonth d => some {date := {d with day := 1}}
  | .dateTime d t => some ⟨d,t⟩
  | .zonedUTC x => utc x
  | _ => none

def Civil.index (a : Civil) := a.date.year * 12 + a.date.month - 1

def Civil.months (a : Civil) (months : Int) : Civil :=
  let i := a.index + months
  let y := i / 12
  let m := (i % 12).toNat + 1
  ⟨⟨y,m,min a.date.day (days y m)⟩,a.time⟩

def Civil.shift (a : Civil) (width n : Int) := a.months (width*n)

structure Shift (a : Civil) (width n : Int) (b : Civil) : Prop where
  add : b = a.shift width n
  index : b.index = a.index + width*n
  valid : b.date.dateTime b.time = true

def suitable (a : Civil) (width n : Int) :=
  let b := a.shift width n
  decide (b.index = a.index + width*n) && b.date.dateTime b.time

theorem suitable_shift {a width n} (h : suitable a width n = true) :
    Shift a width n (a.shift width n) := by
  obtain ⟨idx,valid⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨rfl,of_decide_eq_true idx,valid⟩

end JsProof.Objects.Temporal.Rounding
