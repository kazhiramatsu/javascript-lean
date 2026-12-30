import ObjectTemporalSpanSeriesFixed

/-!
Derive ISO local dates at the shared fixed offset. The exact calendar
difference carries witnesses for both maximal year and maximal month
steps and for the residual elapsed time. Folding years into months
preserves both the month displacement and the clock remainder.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.SpanSeries
open Values (Number Text)
open Precision (Fields Settings)
open Options (Measure Field)
open Rounding (Mode Civil orient)
variable {f : Family} {a b x y : Payload} {d : Duration} {since : Bool}
variable {u : Units} {k n : Int} {s t : Civil}

def wall (offset : Int) : Payload → Option Civil
  | .zonedUTC n => Rounding.utc (n + offset)
  | x => if offset = 0 then Rounding.civil x else none

inductive Local (offset : Int) (s : Civil) : Payload → Prop where
  | zoned {n : Int} : s.date.dateTime s.time = true → s.epoch = n + offset →
      Local offset s (.zonedUTC n)
  | plain {v : Payload} : offset = 0 → Rounding.civil v = some s → Local offset s v

theorem local_time {offset : Int} (eq : wall offset x = some s) : Local offset s x := by
  cases x with
  | zonedUTC n =>
    have got := Rounding.utc_exact (ns := n + offset) (t := s) eq
    exact .zoned got.1 got.2
  | _ =>
    unfold wall at eq
    dsimp only at eq
    split at eq
    · exact .plain (by assumption) eq
    · cases eq

def unitMonths (first : Measure) (d : Duration) :=
  if first = .month then {d with years := 0,months := d.years * 12 + d.months} else d

def precise (f : Family) (u : Units) :=
  decide (u.first = .year ∨ u.first = .month) &&
    decide (Precision.defaults f = some u.last.unit ∧ u.last.increment = 1)

def calendar (since : Bool) (u : Units) (offset : Int) (a b : Payload) : Option Duration := do
  guard (precise a.family u)
  let s ← wall offset a
  let t ← wall offset b
  let d ← Exact.calendar since s t
  let result := unitMonths u.first d
  guard result.valid
  return result

structure Calendar (since : Bool) (u : Units) (offset : Int) (a b : Payload)
    (d : Duration) : Prop where
  first : u.first = .year ∨ u.first = .month
  exact : Precision.defaults a.family = some u.last.unit ∧ u.last.increment = 1
  valid : d.valid = true
  localFields : ∃ s t e, Local offset s a ∧ Local offset t b ∧
    Exact.Calendar since s t e ∧ d = unitMonths u.first e ∧
    d.years * 12 + d.months = e.years * 12 + e.months ∧ d.normalized = e.normalized

theorem calendar_correct {offset : Int} (ok : calendar since u offset a b = some d) :
    Calendar since u offset a b d := by
  obtain ⟨_,mode,ok⟩ := Exact.next ok
  obtain ⟨s,left,ok⟩ := Exact.next ok
  obtain ⟨t,right,ok⟩ := Exact.next ok
  obtain ⟨e,total,ok⟩ := Exact.next ok
  obtain ⟨_,valid,ok⟩ := Exact.next ok
  cases ok
  unfold guard at mode valid
  split at mode <;> try cases mode
  split at valid <;> try cases valid
  rename_i enabled good
  rw [precise,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at enabled
  refine ⟨enabled.1,enabled.2,good,_,_,_,local_time left,local_time right,
    Exact.exact_calendar total,rfl,?_,?_⟩
  · unfold unitMonths
    split
    · dsimp only
      rw [Int.zero_mul,Int.zero_add]
    · rfl
  · unfold unitMonths
    split <;> rfl

end JsProof.Objects.Temporal.SpanSeries
