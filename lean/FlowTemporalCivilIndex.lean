import FlowTemporalCivilDates

/-!
Index monotonicity from a civil epoch inequality needs only validity
of the date and clock fields. The model's stricter instant cutoffs need
not be assumed for the first day of a YearMonth.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalCivilOrder
open Objects Objects.Temporal Rounding
variable {a b : Civil} {d e : Date} {y z : Int} {m n : Nat}

theorem digit {n limit k digit : Nat} (hn : n < limit) (hd : digit < k) :
    n * k + digit < limit * k := by
  have step := Nat.mul_le_mul_right k (Nat.succ_le_of_lt hn)
  rw [Nat.succ_mul] at step
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hd _) step

theorem clock_bound {t : Time} (ok : t.valid = true) : (t.ns : Int) < nsPerDay := by
  rw [Time.valid,decide_eq_true_eq] at ok
  obtain ⟨h,m,s,ms,us,ns⟩ := ok
  exact Int.ofNat_lt.mpr (digit (digit (digit (digit (digit h m) s) ms) us) ns)

theorem epoch_strict (ha : Good a) (hb : Good b) (lt : a.index < b.index) :
    a.epoch < b.epoch := by
  have days := Int.mul_le_mul_of_nonneg_right (Int.add_one_le_of_lt (day_order ha hb lt))
    (show 0 ≤ nsPerDay by decide)
  rw [Int.add_mul,Int.one_mul] at days
  have later : b.date.epochDays*nsPerDay ≤ b.epoch := Int.le_add_of_nonneg_right (Int.natCast_nonneg _)
  exact Int.lt_of_lt_of_le (Int.add_lt_add_left (clock_bound ha.2) _)
    (Int.le_trans days later)

theorem epoch_index (ha : Good a) (hb : Good b) (h : a.epoch ≤ b.epoch) :
    a.index ≤ b.index :=
  Int.not_lt.mp (fun lt => Int.not_lt.mpr h (epoch_strict hb ha lt))

theorem source_good {x : Payload} (ok : x.valid = true) (hit : civil x = some a) :
    Good a := by
  cases x <;> rw [civil] at hit
  case zonedUTC => exact Good.valid (utc_exact hit).1
  case date d =>
    cases hit
    exact ⟨((dateTime_iff d {hour := 12}).mp ok).1,rfl⟩
  case dateTime d t => cases hit; exact Good.valid ok
  case yearMonth d =>
    cases hit
    have h := bounds (Bool.and_eq_true_iff.mp ok).1
    refine ⟨?_,rfl⟩
    exact decide_eq_true ⟨h.1,h.2.1,Nat.le_refl 1,Nat.le_trans h.2.2.1 h.2.2.2⟩
  all_goals cases hit

end JsProof.Test262.TemporalCivilOrder
