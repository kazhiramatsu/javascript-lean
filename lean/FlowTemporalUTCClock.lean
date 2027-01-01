import FlowTemporalUTCMonth

/-!
Invert six base-60 and base-1000 clock digits. Euclidean division,
rather than truncation toward zero, recovers the day and nonnegative
time of day even before the epoch.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalCivilOrder
open Objects Objects.Temporal Rounding
variable {a : Civil} {d : Date} {t : Time} {x y z n : Int} {m : Nat}

theorem quotient {digit base : Nat} (whole : Nat) (limit : digit < base) :
    (whole * base + digit) / base = whole := by
  apply Nat.div_eq_of_lt_le (Nat.le_add_right _ _)
  rw [Nat.succ_mul]
  exact Nat.add_lt_add_left limit _

theorem remainder {digit base : Nat} (whole : Nat) (limit : digit < base) :
    (whole * base + digit) % base = digit := by
  rw [Nat.mul_comm,Nat.mul_add_mod,Nat.mod_eq_of_lt limit]

theorem recover_clock (ok : t.valid = true) (ns : Int)
    (hit : (ns % nsPerDay).toNat = t.ns) : clock ns = t := by
  rw [Time.valid,decide_eq_true_eq] at ok
  obtain ⟨_,minute,second,ms,us,nano⟩ := ok
  rw [clock,hit]
  dsimp only [Time.ns]
  rw [show 3600000000000 = 60000000000 * 60 by decide,← Nat.div_div_eq_div_mul,
    show 60000000000 = 1000000000 * 60 by decide,← Nat.div_div_eq_div_mul,
    show 1000000000 = 1000000 * 1000 by decide,← Nat.div_div_eq_div_mul,
    show 1000000 = 1000 * 1000 by decide,← Nat.div_div_eq_div_mul,
    quotient _ nano,quotient _ us,quotient _ ms,quotient _ second,quotient _ minute,
    remainder _ minute,remainder _ second,remainder _ ms,remainder _ us,remainder _ nano]

theorem clock_exact (ok : t.valid = true) : clock (d.utc t) = t := by
  apply recover_clock ok
  rw [Date.utc,Int.add_comm,Int.add_mul_emod_self_right,
    Int.emod_eq_of_lt (Int.natCast_nonneg _) (clock_bound ok),Int.toNat_natCast]

theorem day_exact (ok : t.valid = true) :
    d.utc t / nsPerDay = d.epochDays := by
  rw [Date.utc,Int.add_comm,Int.add_mul_ediv_right _ _ (by decide : nsPerDay ≠ 0),
    Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _) (clock_bound ok),Int.zero_add]

theorem propose_exact (ok : Good a) : propose a.epoch = a := by
  unfold propose
  dsimp only [Civil.epoch]
  rw [day_exact ok.2,exact_year ok.1,exact_month ok.1,exact_day ok.1,clock_exact ok.2]

theorem utc_iff : utc n = some a ↔ a.date.dateTime a.time = true ∧ a.epoch = n := by
  refine ⟨utc_exact,?_⟩
  rintro ⟨valid,rfl⟩
  rw [utc,propose_exact (Good.valid valid)]
  dsimp only
  rw [valid,decide_eq_true rfl]
  rfl

end JsProof.Test262.TemporalCivilOrder
