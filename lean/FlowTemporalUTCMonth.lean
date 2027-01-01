import FlowTemporalUTCYear

/-!
Invert the backward month scan. The partition bound ensures the last
day in a month precedes every later month start. Thus the search never
skips a real month even across February in a leap year.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalCivilOrder
open Objects Objects.Temporal Rounding
variable {a : Civil} {d : Date} {t : Time} {x y z n : Int} {m : Nat}

def withinYear (d : Date) := beforeMonth d.year d.month + (d.day - 1)

theorem day_of_year (h : d.valid = true) :
    (d.epochDays - beforeYear d.year).toNat = withinYear d := by
  have eq : d.epochDays = ↑(withinYear d) + beforeYear d.year := by
    rw [Date.epochDays,Int.add_sub_assoc,Int.add_assoc,withinYear,Int.natCast_add,
      Int.natCast_sub (bounds h).2.2.1,Int.natCast_one,Int.add_comm (beforeYear d.year)]
  rw [eq,Int.add_sub_cancel,Int.toNat_natCast]

theorem next_month (h : d.valid = true) (more : d.month < m) (hi : m ≤ 12) :
    withinYear d < beforeMonth d.year m := by
  have bound := (partition d.year ⟨d.month,Nat.lt_succ_of_le (bounds h).2.1⟩).2
    ⟨m,Nat.lt_succ_of_le hi⟩ more
  have before := Nat.sub_lt (bounds h).2.2.1 (by decide : 0 < 1)
  have day := Nat.lt_of_lt_of_le before (bounds h).2.2.2
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left day _) bound

theorem locate_month (h : d.valid = true) (lo : d.month ≤ m) (hi : m ≤ 12) :
    proposeMonth d.year (withinYear d) m = d.month := by
  induction m with
  | zero => exact False.elim (Nat.not_lt.mpr lo (bounds h).1)
  | succ n ih =>
    rw [proposeMonth]
    by_cases late : d.month < n + 1
    · rw [ite_eq_right (Nat.not_le.mpr (next_month h late hi))]
      exact ih (Nat.le_of_lt_succ late) (Nat.le_trans (Nat.le_succ _) hi)
    · have eq := Nat.le_antisymm lo (Nat.le_of_not_lt late)
      rw [← eq,ite_eq_left (show beforeMonth d.year d.month ≤ withinYear d from
        Nat.le_add_right _ _)]

theorem exact_month (h : d.valid = true) :
    proposeMonth d.year (d.epochDays - beforeYear d.year).toNat 12 = d.month := by
  rw [day_of_year h]
  exact locate_month h (bounds h).2.1 (Nat.le_refl _)

theorem exact_day (h : d.valid = true) :
    (d.epochDays - beforeYear d.year).toNat + 1 - beforeMonth d.year d.month = d.day := by
  rw [day_of_year h,withinYear,Nat.add_assoc,Nat.sub_add_cancel (bounds h).2.2.1,
    Nat.add_sub_cancel_left]

end JsProof.Test262.TemporalCivilOrder
