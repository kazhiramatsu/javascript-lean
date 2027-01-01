import FlowTemporalCivilMonth

/-!
Order civil dates by their month indices. This inequality applies to
negative Gregorian years as well as dates on either side of a leap day.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalCivilOrder
open Objects Objects.Temporal Rounding
variable {a b : Civil} {d e : Date} {y z : Int} {m n : Nat}

def Good (a : Civil) : Prop := a.date.valid = true ∧ a.time.valid = true

theorem Good.valid (ok : a.date.dateTime a.time = true) : Good a := by
  have parts := (dateTime_iff _ _).mp ok
  exact ⟨parts.1,parts.2.1⟩

def start (d : Date) := beforeYear d.year + beforeMonth d.year d.month

theorem bounds (h : d.valid = true) :
    1 ≤ d.month ∧ d.month ≤ 12 ∧ 1 ≤ d.day ∧ d.day ≤ days d.year d.month :=
  of_decide_eq_true h

theorem from_start (h : d.valid = true) : start d ≤ d.epochDays := by
  rw [Date.epochDays,Int.add_sub_assoc]
  exact Int.le_add_of_nonneg_right (Int.sub_nonneg.mpr (Int.ofNat_le.mpr (bounds h).2.2.1))

theorem until_next (h : d.valid = true) :
    d.epochDays < beforeYear d.year + ↑(beforeMonth d.year d.month + days d.year d.month) := by
  rw [Date.epochDays,Int.natCast_add,← Int.add_assoc]
  exact Int.lt_of_lt_of_le (Int.sub_lt_self _ (by decide))
    (Int.add_le_add_left (Int.ofNat_le.mpr (bounds h).2.2.2) _)

theorem earlier_year (hd : d.valid = true) (he : e.valid = true) (lt : d.year < e.year) :
    d.epochDays < e.epochDays := by
  have sum := (partition d.year ⟨d.month,Nat.lt_succ_of_le (bounds hd).2.1⟩).1
  have upper := Int.add_le_add_left (Int.ofNat_le.mpr sum) (beforeYear d.year)
  rw [year_step] at upper
  have after : beforeYear e.year ≤ start e := Int.le_add_of_nonneg_right (Int.natCast_nonneg _)
  exact Int.lt_of_lt_of_le (until_next hd) <| Int.le_trans upper <|
    Int.le_trans (year_mono (Int.add_one_le_of_lt lt)) (Int.le_trans after (from_start he))

theorem earlier_month (hd : d.valid = true) (he : e.valid = true)
    (same : d.year = e.year) (lt : d.month < e.month) : d.epochDays < e.epochDays := by
  have sum := (partition d.year ⟨d.month,Nat.lt_succ_of_le (bounds hd).2.1⟩).2 ⟨e.month,Nat.lt_succ_of_le (bounds he).2.1⟩ lt
  have upper := Int.add_le_add_left (Int.ofNat_le.mpr sum) (beforeYear d.year)
  have last := from_start he
  rw [start,← same] at last
  exact Int.lt_of_lt_of_le (until_next hd) (Int.le_trans upper last)

theorem months_order (hd : d.valid = true) (he : e.valid = true) (lt : d.year < e.year) :
    d.year * 12 + d.month < e.year * 12 + e.month := by
  have boundary := Int.mul_le_mul_of_nonneg_right (Int.add_one_le_of_lt lt)
    (by decide : (0 : Int) ≤ 12)
  rw [Int.add_mul,Int.one_mul] at boundary
  have endYear := Int.add_le_add_left (Int.ofNat_le.mpr (bounds hd).2.1) (d.year * 12)
  have firstMonth : (0:Int) < e.month := Int.ofNat_lt.mpr (bounds he).1
  exact Int.lt_of_le_of_lt (Int.le_trans endYear boundary) (Int.lt_add_of_pos_right _ firstMonth)

theorem lt_or_equal (h : y ≤ z) : y < z ∨ y = z :=
  if ht : y < z then .inl ht else .inr (Int.le_antisymm h (Int.not_lt.mp ht))

theorem day_order (ha : Good a) (hb : Good b) (idx : a.index < b.index) :
    a.date.epochDays < b.date.epochDays := by
  rw [Civil.index,Civil.index,Int.sub_eq_add_neg,Int.sub_eq_add_neg] at idx
  have cmp := Int.lt_of_add_lt_add_right idx
  have le := Int.not_lt.mp (fun bad => Int.lt_asymm cmp (months_order hb.1 ha.1 bad))
  rcases lt_or_equal le with lt | same
  · exact earlier_year ha.1 hb.1 lt
  · rw [same] at cmp
    exact earlier_month ha.1 hb.1 same (Int.ofNat_lt.mp (Int.lt_of_add_lt_add_left cmp))

end JsProof.Test262.TemporalCivilOrder
