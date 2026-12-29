import ObjectTemporalRoundCivil

/-!
GetISODateTimeFor at a fixed offset. Balance the local clock with Euclidean
division even before 1970. Check both the Gregorian reconstruction and the
independently computed clock before admitting a wall time.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.Epoch
open Values (Number Text)

open Rounding (Civil Balanced)

def wall (n offset : Int) : Option Civil := do
  let x := n + offset
  let c ← Rounding.utc x
  let t ← Rounding.checkedClock x
  guard (t = c.time)
  return c

structure Local (n offset : Int) (c : Civil) : Prop where
  valid : c.date.dateTime c.time = true
  clock : Balanced (n+offset) c.time
  days : c.date.epochDays = (n+offset) / nsPerDay
  recover : c.date.utc c.time - offset = n

theorem local_time {n offset c} (ok : wall n offset = some c) : Local n offset c := by
  unfold wall at ok
  dsimp only at ok
  cases eq : Rounding.utc (n+offset) with
  | none => rw [eq] at ok; cases ok
  | some a =>
    rw [eq] at ok
    change (Rounding.checkedClock (n+offset) >>= _) = some c at ok
    cases ht : Rounding.checkedClock (n+offset) with
    | none => rw [ht] at ok; cases ok
    | some t =>
      rw [ht] at ok
      change ((guard (t = a.time) : Option Unit) >>= _) = some c at ok
      unfold guard at ok
      split at ok
      · next same =>
        cases ok
        obtain ⟨valid,back⟩ := Rounding.utc_exact eq
        rw [same] at ht
        have clock := Rounding.balanced ht
        change c.date.utc c.time = n + offset at back
        refine ⟨valid,clock,?_,by rw [back,Int.add_sub_cancel]⟩
        have day := clock.recover
        unfold Date.utc at back
        have eq := congrArg (fun x : Int => x - c.time.ns) (back.trans day.symm)
        simp only [Int.add_sub_cancel] at eq
        exact Int.eq_of_mul_eq_mul_right (by decide : nsPerDay ≠ 0) eq
      · cases ok

theorem previous_day {n offset c} (ok : Local n offset c) (earlier : n + offset < 0)
    (near : -nsPerDay ≤ n + offset) : c.date.epochDays = -1 := by
  rw [ok.days]
  have pos : 0 < nsPerDay := by decide
  have upper : (n+offset) / nsPerDay < 0 := (Int.ediv_lt_iff_lt_mul pos).mpr
    (by rw [Int.zero_mul]; exact earlier)
  exact Int.le_antisymm (Int.le_of_lt_add_one upper)
    ((Int.le_ediv_iff_mul_le pos).mpr (by rw [Int.neg_mul,Int.one_mul]; exact near))

end JsProof.Objects.Temporal.Epoch
