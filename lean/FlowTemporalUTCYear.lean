import FlowTemporalUTCCycle

/-!
Recover a civil year from an epoch day. The estimated year is within
one year of the true one. The two comparisons in proposeYear select
the exact year even at January 1 and either end of a leap year.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalCivilOrder
open Objects Objects.Temporal Rounding
variable {a : Civil} {d : Date} {t : Time} {x y z n : Int} {m : Nat}

def estimateYear (day : Int) := 1970 + day * 400 / 146097

theorem bracket (lo : beforeYear y ≤ n) (hi : n < beforeYear (y+1)) :
    y ≤ estimateYear n + 1 ∧ estimateYear n ≤ y+1 := by
  have lower := Int.le_trans (near_year y).1
    (Int.mul_le_mul_of_nonneg_right lo (by decide : (0:Int) ≤ 400))
  have upper := Int.lt_of_lt_of_le (Int.mul_lt_mul_of_pos_right hi (by decide : (0:Int) < 400))
    (near_year (y+1)).2
  have left := (Int.le_ediv_iff_mul_le (by decide : (0:Int)<146097)).mpr lower
  have right := (Int.ediv_lt_iff_lt_mul (by decide : (0:Int)<146097)).mpr upper
  constructor
  · have h := Int.add_le_add_right left 1971
    rw [Int.sub_add_cancel,show (1971:Int) = 1970+1 by decide,← Int.add_assoc,
      Int.add_comm _ 1970] at h
    exact h
  · have h := Int.add_lt_add_right right 1970
    rw [show (1970:Int) = 1969+1 by decide,← Int.add_assoc (y+1-1969) 1969,Int.sub_add_cancel,
      Int.add_comm _ (1969+1)] at h
    exact Int.le_of_lt_add_one h

theorem locate_year (lo : beforeYear y ≤ n) (hi : n < beforeYear (y+1)) :
    proposeYear n = y := by
  let guess := estimateYear n
  obtain ⟨lower,upper⟩ := bracket lo hi
  change (if n < beforeYear guess then guess-1
    else if beforeYear (guess+1) ≤ n then guess+1 else guess) = y
  split
  next early =>
    have prev : y < guess := Int.lt_of_not_ge (fun le =>
      Int.not_lt.mpr (Int.le_trans (year_mono le) lo) early)
    have same := Int.le_antisymm upper (Int.add_one_le_of_lt prev)
    change guess = y+1 at same
    rw [same,Int.add_sub_cancel]
  next after =>
    have g := Int.not_lt.mp after
    split
    next late =>
      have prev : guess < y := Int.lt_of_not_ge (fun le =>
        Int.not_lt.mpr (Int.le_trans (year_mono (Int.add_le_add_right le 1)) late) hi)
      exact Int.le_antisymm (Int.add_one_le_of_lt prev) lower
    next before =>
      refine Int.le_antisymm (Int.not_lt.mp ?_) (Int.not_lt.mp ?_)
      · intro more
        exact Int.not_lt.mpr (Int.le_trans (year_mono (Int.add_one_le_of_lt more)) g) hi
      · intro less
        exact before (Int.le_trans (year_mono (Int.add_one_le_of_lt less)) lo)

theorem exact_year (h : d.valid = true) : proposeYear d.epochDays = d.year := by
  have sum := (partition d.year ⟨d.month,Nat.lt_succ_of_le (bounds h).2.1⟩).1
  have hi := Int.add_le_add_left (Int.ofNat_le.mpr sum) (beforeYear d.year)
  rw [year_step] at hi
  have lo : beforeYear d.year ≤ start d := Int.le_add_of_nonneg_right (Int.natCast_nonneg _)
  exact locate_year (Int.le_trans lo (from_start h)) (Int.lt_of_lt_of_le (until_next h) hi)

end JsProof.Test262.TemporalCivilOrder
