import ObjectTemporalRenderFields

/-!
A time-only duration can be rounded on a single integer coordinate.
Keep the original hour as the largest nonzero unit unless an explicit
minute unit is requested. A signed remainder uses truncating division.
Recover the rounded coordinate exactly before formatting or observing.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 25000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.Render
open Rounding (Civil orient toward)
open Options (Measure ascii)
open Values (Text)

open Rounding (Mode)

def clockOnly (d : Duration) :=
  decide (d.years = 0 ∧ d.months = 0 ∧ d.weeks = 0 ∧ d.days = 0 ∧ d.hours ≠ 0)

def rebalance (minutes : Bool) (n : Int) : Duration :=
  let d := ISO.Bounds.decompose .hour n
  if minutes then {d with hours := 0, minutes := d.hours * 60 + d.minutes} else d

def roundAt (minutes : Bool) (m : Mode) (u : Measure) (d : Duration) (k : Int) : Option Duration :=
  let n := Rounding.signed m d.normalized k
  let r := rebalance minutes n
  if clockOnly d && !u.date && r.valid && decide (r.normalized = n) then some r else none

def roundTime (minutes : Bool) (m : Mode) (u : Measure) (d : Duration) :=
  (Rounding.step u).bind (roundAt minutes m u d)

structure ClockResult (minutes : Bool) (m : Mode) (u : Measure) (d r : Duration) : Prop where
  shape : d.years = 0 ∧ d.months = 0 ∧ d.weeks = 0 ∧ d.days = 0 ∧ d.hours ≠ 0
  time : u.date = false
  valid : r.valid = true
  chosen : ∃ k, Rounding.step u = some k ∧
    Rounding.Difference m d.normalized k r.normalized
  fields : r = rebalance minutes r.normalized

variable {minutes : Bool} {m : Mode} {u : Measure} {d r : Duration} {k : Int}

theorem rounded (h : roundTime minutes m u d = some r) : ClockResult minutes m u d r := by
  unfold roundTime at h
  obtain ⟨n,step,h⟩ := Exact.next h
  have positive : 0 < n := by cases u <;> cases step <;> decide
  unfold roundAt at h
  dsimp only at h
  split at h
  · next ok =>
    simp only [clockOnly,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at ok
    obtain ⟨⟨⟨spec,time⟩,valid⟩,exact⟩ := ok
    cases h
    refine ⟨spec,time,valid,⟨n,step,?_⟩,?_⟩
    · rw [exact]
      exact (Rounding.signed_iff positive).mp rfl
    · rw [exact]
  · cases h

def durationText (p : Precision) (r : Duration) : Text :=
  let hours := if r.hours = 0 then [] else decimal r.hours.natAbs ++ [72]
  let minutes := if r.minutes = 0 then [] else decimal r.minutes.natAbs ++ [77]
  let ns := ((r.milliseconds * 1000 + r.microseconds) * 1000 + r.nanoseconds).natAbs
  let sign := if r.normalized < 0 then [45] else []
  sign ++ [80,84] ++ hours ++ minutes ++ decimal r.seconds.natAbs ++ fraction p ns ++ [83]

def describe (m : Mode) (p : Precision) (d : Duration) (s : Text) :=
  decide (p ≠ .auto ∧ p ≠ .minute) &&
    (roundTime false m p.measure d).any (fun r => decide (durationText p r = s))

theorem described {p : Precision} {s : Text} (h : describe m p d s = true) :
    (p ≠ .auto ∧ p ≠ .minute) ∧
    ∃ r, ClockResult false m p.measure d r ∧ durationText p r = s := by
  obtain ⟨shape,result⟩ := Bool.and_eq_true_iff.mp h
  cases hit : roundTime false m p.measure d <;> rw [hit] at result
  · cases result
  exact ⟨of_decide_eq_true shape,_,rounded hit,of_decide_eq_true result⟩

end JsProof.Objects.Temporal.Render
