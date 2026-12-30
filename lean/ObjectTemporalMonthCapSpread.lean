import ObjectTemporalMonthReferenceDate
import ObjectTemporalMonthBoundLimit

/-!
Every month in the checked tables has at most thirty days by
construction of the packed rows. In an arithmetic calendar the
leap-year pattern dominates every corresponding ordinary month.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.MonthCap
open Values (Number Text)
open Civil CalendarMonth
open MonthReference (Period Chosen Complete)

def dominates : List Nat → List Nat → Bool
  | [],_ => true
  | _,[] => false
  | i::xs,j::ys => decide (i ≤ j) && dominates xs ys

theorem bound {lo hi : List Nat} {i n : Nat} (all : dominates lo hi)
    (hit : width lo i = some n) : ∃ k, width hi i = some k ∧ n ≤ k := by
  induction lo generalizing hi i with
  | nil => cases i <;> cases hit
  | cons v vs ih =>
    cases hi with
    | nil => cases all
    | cons w ws =>
      rw [dominates,Bool.and_eq_true,decide_eq_true_eq] at all
      cases i with
      | zero => cases hit; exact ⟨w,rfl,all.1⟩
      | succ i => exact ih (hi := ws) (i := i) all.2 hit

theorem maximum (p : CalendarYear.Pattern) (extra : Bool) :
    dominates (p.widths extra) (p.widths true) := by
  cases p <;> cases extra <;> decide

def small (z : Year) : Prop := ∀ i n, width z.widths i = some n → n ≤ 30

theorem packed {count bits i n : Nat} (hit : width (unpack count bits) i = some n) : n ≤ 30 := by
  induction count generalizing i bits with
  | zero => cases i <;> cases hit
  | succ k ih =>
    cases i with
    | zero =>
      cases hit
      exact Nat.add_le_add_left (Nat.le_of_lt_succ (Nat.mod_lt bits (by decide : 0 < 2))) 29
    | succ i => exact ih hit

theorem expanded (r : CalendarData.Row) : small (expand r) :=
  fun _ _ hit => packed hit

theorem tabular {rs : List CalendarData.Row} {n : Nat} {z : Year}
    (ok : rowAt rs n = some z) : small z := by
  induction rs generalizing n with
  | nil => rw [rowAt] at ok; cases ok
  | cons r rs ih =>
    cases n with
    | zero => rw [rowAt] at ok; cases ok; exact expanded _
    | succ i => exact ih ok

end JsProof.Objects.Temporal.MonthCap
