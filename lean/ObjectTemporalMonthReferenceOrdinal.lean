import ObjectTemporalMonthReferenceCoverage

/-!
Month numbers are uniquely recoverable from valid codes, even at
a leap insertion. Thus checking one ordinal per year suffices to find
every occurrence of the specified code and day in the ISO window.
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

variable {p : Period} {c : Code} {d m : Nat} {day : Int}

theorem inverse (z : Year) (m : Nat) : z.propose (z.code m) = m := by
  unfold Year.code
  cases slot : z.leapAfter with
  | none => rw [Year.propose,slot]
  | some l =>
    dsimp only
    by_cases after : m > l
    · rw [ite_eq_left after,Year.propose,slot]
      cases m with
      | zero => cases after
      | succ n =>
        change (if decide (n+1 = l+1) || decide (n > l) then n+1 else n) = n+1
        apply ite_eq_left
        rw [Bool.or_eq_true,decide_eq_true_eq,decide_eq_true_eq]
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ after) with eq | gt
        · exact .inl (congrArg Nat.succ eq.symm)
        · exact .inr gt
    · rw [ite_eq_right after,Year.propose,slot]
      change (if false || decide (m > l) then m+1 else m) = m
      rw [decide_eq_false after]
      rfl

theorem ordinal {z : Year} (positive : 0 < m) (small : m ≤ z.widths.length)
    (eq : z.code m = c) : z.ordinal c = some m := by
  rw [← eq,Year.ordinal,inverse]
  exact ite_eq_left ⟨positive,small,rfl⟩

def Period.atCode (p : Period) (c : Code) (d : Nat) : Option Int :=
  match p.data.ordinal c with
  | none => none
  | some m =>
    let day := p.data.local m d
    if (Place.mk p.year m d).fits p.data ∧ firstDay ≤ day ∧ day < stopDay
      then some day else none

def Occurs (p : Period) (c : Code) (d : Nat) (day : Int) :=
  ∃ m, 0 < m ∧ m ≤ p.data.widths.length ∧ p.data.code m = c ∧
    (Place.mk p.year m d).fits p.data ∧ firstDay ≤ day ∧ day < stopDay ∧
    p.data.local m d = day

theorem occurrence : p.atCode c d = some day ↔ Occurs p c d day := by
  constructor
  · unfold Period.atCode
    intro h
    split at h
    · cases h
    · rename_i m result
      dsimp only at h
      split at h
      · rename_i valid
        cases h
        have ord := code_of_ordinal result
        exact ⟨m,ord.1,ord.2.1,ord.2.2,valid.1,valid.2.1,valid.2.2,rfl⟩
      · cases h
  · rintro ⟨i,pos,small,code,good,lo,hi,rfl⟩
    rw [Period.atCode,ordinal pos small code]
    exact ite_eq_left ⟨good,lo,hi⟩

end JsProof.Objects.Temporal.MonthReference
