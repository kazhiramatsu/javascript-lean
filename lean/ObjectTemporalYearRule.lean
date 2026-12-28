import ObjectTemporalYearFloor

/-!
The 100-year exception is a subset of the 4-year condition and the
400-year restoration is a subset of both. Reduce the Persian rule to
the two residues in one 33-year cycle, independently of the year bound.
-/
set_option backward.match.sparseCases false
namespace JsProof.Objects.Temporal.CalendarYear

theorem gregorian (y : Int) :
    beforeYear (y+1) - beforeYear y = 365 + (if leap y then 1 else 0) := by
  have century (h : y%100 = 0) : y%4 = 0 :=
    Int.dvd_iff_emod_eq_zero.mp (Int.dvd_trans (by decide : (4:Int) ∣ 100)
      (Int.dvd_iff_emod_eq_zero.mpr h))
  have restore (h : y%400 = 0) : y%100 = 0 :=
    Int.dvd_iff_emod_eq_zero.mp (Int.dvd_trans (by decide : (100:Int) ∣ 400)
      (Int.dvd_iff_emod_eq_zero.mpr h))
  have linear : 365*(y+1-1970) - 365*(y-1970) = 365 := by
    rw [← Int.mul_sub,sub_delta,Int.sub_self,Int.sub_zero,straight,Int.mul_one]
  unfold beforeYear
  rw [Int.add_sub_cancel,add_delta,sub_delta,add_delta,linear]
  rw [sub_delta _ 492 _ 492,sub_delta _ 19 _ 19,sub_delta _ 4 _ 4]
  simp only [Int.sub_self,Int.sub_zero,
    crossed y (p:=4) (by decide),crossed y (p:=100) (by decide),
    crossed y (p:=400) (by decide)]
  by_cases c : y%100 = 0
  · by_cases z : y%400 = 0 <;> simp [leap,c,z,century c]
  · have n := mt restore c
    by_cases f : y%4 = 0 <;> simp [leap,c,f,n]

theorem residues (y : Int) :
    (8*y-4)%33 < 8 ↔ (25*y+11)%33 < 8 := by
  have bounded : ∀ x : Fin 33,
      ((8%33 * (x.val:Int))%33 - 4%33)%33 < 8 ↔
        ((25%33 * (x.val:Int))%33 + 11%33)%33 < 8 := by decide
  have pos := Int.emod_nonneg y (by decide : (33:Int) ≠ 0)
  have n : (y%33).toNat < 33 := (Int.toNat_lt pos).mpr (Int.emod_lt_of_pos y (by decide))
  have h := bounded ⟨_,n⟩
  simp only [Int.toNat_of_nonneg pos] at h
  rw [Int.sub_emod,Int.add_emod,Int.mul_emod 8 y,Int.mul_emod 25 y]
  exact h

theorem persian (y : Int) :
    (8*(y+1)-12)/33 - (8*y-12)/33 =
      if (25*y+11)%33 < 8 then 1 else 0 := by
  have h := carry (8*y-4) (w:=8) (p:=33) (by decide) (by decide)
  rw [Int.sub_sub,show (4:Int)+8 = 12 by decide] at h
  rw [Int.mul_add,Int.mul_one,Int.add_sub_assoc,
     show (8:Int)-12 = -4 by decide,← Int.sub_eq_add_neg,h]
  simp only [residues]

theorem alexandrian (y : Int) :
    (y+1)/4 - y/4 = if y%4 = 3 then 1 else 0 := by
  have rem : (y+1)%4 = 0 ↔ y%4 = 3 := by
    have bounded : ∀ x : Fin 4, ((x.val:Int)+1%4)%4 = 0 ↔ (x.val:Int) = 3 := by decide
    have pos := Int.emod_nonneg y (by decide : (4:Int) ≠ 0)
    have n : (y%4).toNat < 4 := (Int.toNat_lt pos).mpr (Int.emod_lt_of_pos y (by decide))
    have h := bounded ⟨_,n⟩
    rw [Int.add_emod]
    simpa only [Int.toNat_of_nonneg pos] using h
  have h := crossed (y+1) (p:=4) (by decide)
  rw [Int.add_sub_cancel] at h
  simp only [h,rem]

theorem tabular (y : Int) :
    (11*(y+1)+3)/30 - (11*y+3)/30 =
      if (14 + 11*y)%30 < 11 then 1 else 0 := by
  have h := carry (14+11*y) (w:=11) (p:=30) (by decide) (by decide)
  rw [Int.add_comm 14,Int.add_sub_assoc,show (14:Int)-11 = 3 by decide] at h
  rw [Int.mul_add,Int.mul_one,Int.add_assoc,show (11:Int)+3 = 14 by decide,
    Int.add_comm 14,h]

end JsProof.Objects.Temporal.CalendarYear
