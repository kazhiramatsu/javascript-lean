import ObjectTemporalMonthBoundProvider

/-!
An impossible code has no witness in any supported year, including
all arithmetic years. An unavailable table entry alone cannot establish
this property. Both overflow modes use the same exclusion.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.MonthBound
open Values (Number Text)
open Civil

variable {s : Civil.System} {z : Year} {y : Int} {m : Nat} {c : Code}

/-- An upper bound and, for leap codes, a permitted insertion point.
These conditions are necessary. No existence claim is made here. -/
def fits (s : Civil.System) (c : Code) :=
  decide (c.number ≤ size s) && (!c.leap || permitted s c.number)

theorem legal (h : Shape s z) (limit : m ≤ z.widths.length) : fits s (z.code m) := by
  unfold Shape at h
  unfold Year.code fits
  cases slot : z.leapAfter with
  | none =>
    rw [slot] at h
    change z.widths.length = size s at h
    rw [h] at limit
    rw [Bool.and_eq_true]
    exact ⟨decide_eq_true limit,rfl⟩
  | some l =>
    rw [slot] at h
    have ⟨count,hi,allowed⟩ := h
    dsimp only
    split
    · rw [count] at limit
      have bound : m-1 ≤ size s := Nat.sub_le_iff_le_add.mpr limit
      rw [Bool.and_eq_true]
      refine ⟨decide_eq_true bound,?_⟩
      by_cases same : m = l+1
      · subst m
        rw [Bool.or_eq_true]
        exact .inr allowed
      · rw [Bool.or_eq_true]
        left
        rw [Bool.not_eq_true']
        exact decide_eq_false same
    · rename_i low
      have bound := Nat.le_trans (Nat.le_of_not_lt low) hi
      rw [Bool.and_eq_true]
      exact ⟨decide_eq_true bound,rfl⟩

def Absent (s : Civil.System) (c : Code) : Prop :=
  ∀ y z, s.plan y = some z → ∀ m, 0 < m → m ≤ z.widths.length → z.code m ≠ c

theorem absent (bad : fits s c = false) : Absent s c := by
  intro y z provider m _ small eq
  have h := legal (plan provider) small
  rw [eq,bad] at h
  cases h

theorem noOrdinal (bad : Absent s c) (provider : s.plan y = some z) : z.ordinal c = none := by
  cases result : z.ordinal c with
  | none => rfl
  | some m =>
    obtain ⟨pos,small,eq⟩ := code_of_ordinal result
    exact False.elim (bad y z provider m pos small eq)

end JsProof.Objects.Temporal.MonthBound
