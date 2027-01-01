import FlowTemporalCivilIndex

/-!
Control the inverse Gregorian year's initial estimate. The Gregorian
leap policy repeats every 400 years. This proof works for negative
years with Euclidean quotients and checks a single complete period.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalCivilOrder
open Objects Objects.Temporal Rounding
variable {a : Civil} {d : Date} {t : Time} {x y z n : Int} {m : Nat}

theorem cycle (y n : Int) : beforeYear (y+400*n) = beforeYear y + 146097*n := by
  have move (d : Int) : y + 400*n - d = y - d + 400*n := by
    rw [Int.sub_eq_add_neg,Int.add_right_comm,Int.sub_eq_add_neg]
  have four : (y-1+400*n) / 4 = (y-1)/4 + 100*n := by
    rw [show (400 : Int) = 4*100 by decide,Int.mul_assoc,Int.add_mul_ediv_left _ _ (by decide)]
  have century : (y-1+400*n) / 100 = (y-1)/100 + 4*n := by
    rw [show (400 : Int) = 100*4 by decide,Int.mul_assoc,Int.add_mul_ediv_left _ _ (by decide)]
  have large : 146097*n = 365 * (400*n) + 100*n + -(4*n) + n := by
    rw [show (146097 : Int) = (365*400+100 + -4)+1 by decide,
      Int.add_mul,Int.add_mul,Int.add_mul,Int.one_mul,Int.neg_mul,Int.mul_assoc]
  rw [beforeYear,beforeYear,move,move,Int.mul_add,four,century,
    Int.add_mul_ediv_left _ _ (by decide),large]
  simp only [Int.sub_eq_add_neg, Int.neg_add, Int.add_assoc, Int.add_comm, Int.add_left_comm]

def Near (y : Int) :=
  (y-1971)*146097 ≤ beforeYear y * 400 ∧ beforeYear y * 400 ≤ (y-1969)*146097

theorem near_period : ∀ y : Fin 400, Near y.val := by
  unfold Near
  decide

theorem near_cycle {y : Int} (h : Near y) (n : Int) : Near (y + 400*n) := by
  have move (d : Int) : (y+400*n-d)*146097 = (y-d)*146097 + 146097*n*400 := by
    rw [Int.sub_eq_add_neg,Int.add_right_comm,Int.add_mul,Int.sub_eq_add_neg,
      Int.mul_comm 400 n,Int.mul_comm (n*400),Int.mul_assoc]
  rw [Near,cycle,Int.add_mul,move,move]
  exact ⟨Int.add_le_add_right h.1 _,Int.add_le_add_right h.2 _⟩

theorem near_year (y : Int) : Near y := by
  have nonneg := Int.emod_nonneg y (by decide : (400:Int) ≠ 0)
  have upper := Int.emod_lt_of_pos y (by decide : (0:Int) < 400)
  have h := near_period ⟨(y%400).toNat,(Int.toNat_lt nonneg).mpr upper⟩
  dsimp only at h
  rw [Int.toNat_of_nonneg nonneg] at h
  have more := near_cycle h (y / 400)
  rw [Int.emod_add_mul_ediv] at more
  exact more

end JsProof.Test262.TemporalCivilOrder
