import ObjectTemporalYearRule
import ObjectTemporalRoundDuration

/-!
Inversion of the Temporal month/year rounding rule. The calendar model
represents valid dates by a Gregorian year, month and day. Reduce the
two month tables to one leap year and one ordinary year without
restricting the actual year or checking individual Test262 programs.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalCivilOrder
open Objects Objects.Temporal Rounding
variable {a b : Civil} {d e : Date} {y z : Int} {m n : Nat}

def representative (y : Int) : Int := if leap y then 2000 else 2001

theorem same_leap : leap (representative y) = leap y := by
  unfold representative
  cases leap y <;> decide

theorem same_start : beforeMonth y m = beforeMonth (representative y) m := by
  unfold beforeMonth
  rw [same_leap]

theorem same_days : days y m = days (representative y) m := by
  unfold days
  rw [same_leap]

def span (y : Int) : Nat := 365 + (if leap y then 1 else 0)

def Partition (y : Int) :=
  ∀ i : Fin 13, beforeMonth y i + days y i ≤ span y ∧
    ∀ j : Fin 13, i.val < j.val → beforeMonth y i + days y i ≤ beforeMonth y j

theorem partition (y : Int) : Partition y := by
  have ready : Partition (representative y) := by
    unfold representative
    cases leap y <;> unfold Partition <;> decide
  intro i
  have spans : span (representative y) = span y := by unfold span; rw [same_leap]
  rw [same_start,same_days,← spans]
  exact ⟨(ready i).1,fun j h => Nat.le_trans ((ready i).2 j h) (Nat.le_of_eq same_start.symm)⟩

theorem year_step (y : Int) : beforeYear y + (span y : Int) = beforeYear (y+1) := by
  have eq := CalendarYear.gregorian y
  have cast : (span y : Int) = beforeYear (y+1) - beforeYear y := by
    rw [eq,span]
    cases leap y <;> rfl
  rw [cast,Int.add_comm,Int.sub_add_cancel]

theorem year_mono (h : y ≤ z) : beforeYear y ≤ beforeYear z := by
  obtain ⟨n,rfl⟩ := Int.le.dest h
  clear h
  induction n with
  | zero => rw [Int.natCast_zero,Int.add_zero]; exact Int.le_refl _
  | succ n ih =>
    rw [Int.natCast_succ,← Int.add_assoc,← year_step]
    exact Int.le_trans ih (Int.le_add_of_nonneg_right (Int.natCast_nonneg _))

end JsProof.Test262.TemporalCivilOrder
