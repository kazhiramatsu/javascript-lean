import ObjectTemporalMonthReferenceWindow

/-!
The checked coverage certificate implies that every ISO day in the
reference interval belongs to a period from the provider, including
both endpoints and the transition from 1972 to 1973.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.MonthReference
open Values (Number Text)
open Civil
open CalendarYear (dateAt)

variable {s : Civil.System} {y next day : Int} {xs : List Period} {p : Period}

theorem scanned {fuel : Nat} (ok : scan s fuel y next = some xs) :
    Covers s y next xs := by
  induction fuel generalizing y next xs with
  | zero => cases ok
  | succ fuel ih =>
    rw [scan] at ok
    split at ok
    · cases ok
      exact .done (by assumption)
    · split at ok
      · cases ok
      · rename_i z data
        split at ok
        · rename_i positive
          cases eq : scan s fuel (y+1) (Period.mk y z).bound with
          | none => rw [eq] at ok; cases ok
          | some tail =>
            rw [eq] at ok
            cases ok
            exact .add data positive.1 positive.2 (ih eq)
        · cases ok

theorem complete (ok : periods s = some xs) : Complete s xs := by
  unfold periods at ok
  cases e : s.plan (startYear s) with
  | none => rw [e] at ok; cases ok
  | some z =>
    rw [e] at ok
    change (guard (z.start ≤ firstDay) >>= fun _ =>
      scan s 145 (startYear s) z.start) = some xs at ok
    rw [guard] at ok
    split at ok
    · exact ⟨_,by assumption,scanned ok⟩
    · cases ok

theorem Covers.includes (cover : Covers s y next xs) (low : next ≤ day) (high : day < stopDay) :
    ∃ p ∈ xs, p.holds day := by
  induction cover with
  | done last => exact False.elim (Int.not_le.mpr high (Int.le_trans last low))
  | @add y next z xs _ start _ _ ih =>
    by_cases lt : day < (Period.mk y z).bound
    · exact ⟨_,.head _,Int.le_trans (Int.le_of_eq start) low,lt⟩
    · obtain ⟨p,mem,inside⟩ := ih (Int.le_of_not_gt lt)
      exact ⟨p,.tail _ mem,inside⟩

theorem everyDay (complete : Complete s xs) (low : firstDay ≤ day) (high : day < stopDay) :
    ∃ p ∈ xs, p.holds day := by
  obtain ⟨_,lo,h⟩ := complete
  exact h.includes (Int.le_trans lo low) high

theorem belongs (cover : Covers s y next xs) (mem : p ∈ xs) :
    s.plan p.year = some p.data ∧ next ≤ p.data.start := by
  induction cover with
  | done _ => cases mem
  | add data start positive _ ih =>
    cases mem with
    | head => exact ⟨data,Int.le_of_eq start.symm⟩
    | tail _ later =>
      obtain ⟨valid,lo⟩ := ih later
      exact ⟨valid,Int.le_trans (Int.le_of_eq start.symm) (Int.le_trans (Int.le_of_lt positive) lo)⟩

end JsProof.Objects.Temporal.MonthReference
