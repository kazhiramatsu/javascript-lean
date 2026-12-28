import ObjectTemporalRoundCivil

/-!
ISO calendar and time regulation with overflow set to constrain.
Positive month and day fields have already passed ToPositiveInteger.
Time fields are clamped independently. In particular an excess minute
never advances the hour.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.Constrain
open Rounding (Civil)
open Values (Number Text)

def date (d : Date) : Date :=
  let m := min d.month 12
  ⟨d.year,m,min d.day (days d.year m)⟩

def clock (t : Time) : Time :=
  ⟨min t.hour 23,min t.minute 59,min t.second 59,
   min t.millisecond 999,min t.microsecond 999,min t.nanosecond 999⟩

theorem clock_valid (t : Time) : (clock t).valid = true := by
  exact decide_eq_true ⟨Nat.lt_succ_of_le (Nat.min_le_right _ _),
    Nat.lt_succ_of_le (Nat.min_le_right _ _),Nat.lt_succ_of_le (Nat.min_le_right _ _),
    Nat.lt_succ_of_le (Nat.min_le_right _ _),Nat.lt_succ_of_le (Nat.min_le_right _ _),
    Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩

theorem unchanged_date {d : Date} (ok : d.valid = true) : date d = d := by
  obtain ⟨_,month,_,day⟩ := of_decide_eq_true ok
  simp only [date,Nat.min_eq_left month,Nat.min_eq_left day]

theorem unchanged_clock {t : Time} (ok : t.valid = true) : clock t = t := by
  obtain ⟨hour,minute,second,ms,us,ns⟩ := of_decide_eq_true ok
  simp only [clock,Nat.min_eq_left (Nat.le_of_lt_succ hour),
    Nat.min_eq_left (Nat.le_of_lt_succ minute),Nat.min_eq_left (Nat.le_of_lt_succ second),
    Nat.min_eq_left (Nat.le_of_lt_succ ms),Nat.min_eq_left (Nat.le_of_lt_succ us),
    Nat.min_eq_left (Nat.le_of_lt_succ ns)]

theorem february_end (year : Int) (day : Nat) (large : 29 ≤ day) :
    date ⟨year,2,day⟩ = ⟨year,2,if leap year then 29 else 28⟩ := by
  have ok : days year 2 ≤ day := by
    rw [days]
    split
    · exact large
    · exact Nat.le_trans (by decide : 28 ≤ 29) large
  exact congrArg (Date.mk year 2) (Nat.min_eq_right ok)

theorem fixed (d : Date) : date (date d) = date d := by
  have m := Nat.min_le_right d.month 12
  have k := Nat.min_le_right d.day (days d.year (min d.month 12))
  simp only [date,Nat.min_eq_left m,Nat.min_eq_left k]

theorem clock_fixed (t : Time) : clock (clock t) = clock t := unchanged_clock (clock_valid t)

end JsProof.Objects.Temporal.Constrain
