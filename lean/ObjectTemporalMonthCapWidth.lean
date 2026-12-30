import ObjectTemporalMonthCapProvider

/-!
A date selected in the ISO search window witnesses existence.
Every later day of this month is excluded in all provider years,
including years outside that window, when this witness attains the cap.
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

variable {s : Civil.System} {c : Code} {m d : Nat}
  {p : Place} {z : Year} {xs : List Period} {v : Date}

theorem limit (data : s.plan p.year = some z) (good : p.fits z) :
    p.day ≤ cap s (z.code p.month) := by
  rcases p with ⟨y,_|m,_|d⟩
  all_goals first | contradiction | skip
  change (match width z.widths m with
    | some w => decide (d < w)
    | none => false) = true at good
  cases h : width z.widths m with
  | none => rw [h] at good; contradiction
  | some n =>
    rw [h] at good
    exact Nat.le_trans (of_decide_eq_true good : d < n) (day_cap data m n h)

def Happens (s : Civil.System) (c : Code) (d : Nat) :=
  ∃ y z m, s.plan y = some z ∧ z.code m = c ∧ (Place.mk y m d).fits z

theorem actual (best : Chosen s xs c d v) : Happens s c d := by
  obtain ⟨p,mem,m,_,_,code,good,_⟩ := best.best.1
  obtain ⟨_,_,coverage⟩ := best.full
  exact ⟨p.year,p.data,m,(MonthReference.belongs coverage mem).1,code,good⟩

theorem atMost (possible : Happens s c d) : d ≤ cap s c := by
  obtain ⟨y,z,m,data,rfl,good⟩ := possible
  exact limit (p := ⟨y,m,d⟩) data good

theorem impossible (over : cap s c < d) : ¬ Happens s c d :=
  fun hit => Nat.not_lt_of_ge (atMost hit) over

def Last (s : Civil.System) (c : Code) (d : Nat) :=
  Happens s c d ∧ ∀ n, d < n → ¬ Happens s c n

theorem last (best : Chosen s xs c d v) (eq : d = cap s c) : Last s c d := by
  refine ⟨actual best,fun n high => impossible ?_⟩
  rw [← eq]
  exact high

theorem unique {n : Nat} (a : Last s c d) (b : Last s c n) : d = n := by
  apply Nat.le_antisymm
  · exact Nat.le_of_not_lt fun lt => b.2 d lt a.1
  · exact Nat.le_of_not_lt fun lt => a.2 n lt b.1

end JsProof.Objects.Temporal.MonthCap
