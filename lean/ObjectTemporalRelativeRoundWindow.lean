import ObjectTemporalSpanSeriesResult
import ObjectTemporalRoundDuration

/-!
Round a relative duration with years as its largest unit. A calendar
window uses the actual number of days between successive anchors.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.RelativeRound
open Values (Number Text)
open Options (Measure Field)
open Rounding (Mode Civil)
variable {a b : Civil} {d e : Duration} {m : Mode} {u : Measure} {h k : Int}

/-- A requested year or month uses an actual pair of neighboring dates
and the unrounded displacement inside the interval. At largestUnit year
the displayed months split at twelve. -/
def calendar (m : Mode) (u : Measure) (a b : Civil) : Option Duration := do
  let width ← Rounding.span u
  let n ← Rounding.calendar m a b width
  let f := if u = .year then Rounding.Form.years else .yearsMonths
  Rounding.display f n

def Calendar (m : Mode) (u : Measure) (a b : Civil) (e : Duration) :=
  ∃ width n, Rounding.span u = some width ∧ Rounding.Relative m a b width n ∧
    Rounding.Display (if u = .year then .years else .yearsMonths) n e

theorem calendar_correct (ok : calendar m u a b = some e) : Calendar m u a b e := by
  obtain ⟨width,unit,ok⟩ := Exact.next ok
  obtain ⟨n,choice,ok⟩ := Exact.next ok
  exact ⟨_,_,unit,Rounding.relative choice,Rounding.displayed ok⟩

def headMonths (d : Duration) := d.years * 12 + d.months

/-- For weeks the rounding result remains expressed in weeks, even at
a month boundary. For days and smaller units use a fresh calendar split
at the rounded destination, verifying the carry into months or years. -/
def finish (u : Measure) (a : Civil) (d : Duration) (n : Int) : Option Duration :=
  if u = .week then do
    let out : Duration := {years:=d.years,months:=d.months,weeks:=n.tdiv (7*nsPerDay)}
    guard (out.valid && decide (out.weeks * (7*nsPerDay) = n))
    return out
  else do
    let t ← Rounding.utc ((a.months (headMonths d)).epoch + n)
    Exact.calendar false a t

inductive Finished (a : Civil) (d : Duration) (n : Int) : Measure → Duration → Prop where
  | weeks {out} : out = ({years:=d.years,months:=d.months,weeks:=n.tdiv (7*nsPerDay)} : Duration) →
      out.valid = true → out.weeks*(7*nsPerDay) = n → Finished a d n .week out
  | balance {unit t out} : unit ≠ Measure.week → t.date.dateTime t.time = true →
      t.epoch = (a.months (headMonths d)).epoch + n →
      Exact.Calendar false a t out → Finished a d n unit out

theorem finished (ok : finish u a d k = some e) : Finished a d k u e := by
  unfold finish at ok
  split at ok
  · subst u
    dsimp only at ok
    obtain ⟨_,valid,ok⟩ := Exact.next ok
    cases ok
    unfold guard at valid
    split at valid <;> try cases valid
    rename_i good
    obtain ⟨v,exactValue⟩ := Bool.and_eq_true_iff.mp good
    exact .weeks rfl v (of_decide_eq_true exactValue)
  · obtain ⟨t,time,ok⟩ := Exact.next ok
    have exactTime := Rounding.utc_exact time
    exact .balance (by assumption) exactTime.1 exactTime.2 (Exact.exact_calendar ok)

end JsProof.Objects.Temporal.RelativeRound
