import ObjectIteratorZipDenseResult

/-!
Any finite number of immutable dense columns, with arbitrary
lengths. Empty input has minimum and maximum zero, as in the
joint iteration harness.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Iteration.Zip
open Values
open Assignment.Closing (Hooks Closed close close_iff)
open Keyed.Constructor (Reason)

variable {S : Type}

namespace Dense

def minimum : List Column → Nat
  | [] => 0
  | [x] => x.items.length
  | x::y::xs => Nat.min x.items.length (minimum (y::xs))

def maximum : List Column → Nat
  | [] => 0
  | x::xs => Nat.max x.items.length (maximum xs)

theorem present_iff {i c} : present i c = true ↔ i < c.items.length := by
  rw [present]
  generalize c.items = xs
  induction xs generalizing i with
  | nil => cases i <;> exact ⟨(by intro h;cases h),fun h => False.elim (Nat.not_lt_zero _ h)⟩
  | cons x xs ih =>
    cases i with
    | zero => exact ⟨fun _ => Nat.zero_lt_succ _,fun _ => rfl⟩
    | succ i => exact ih.trans Nat.succ_lt_succ_iff.symm

theorem any_iff {i : Nat} {xs : List Column} :
    xs.any (present i) = true ↔ i < maximum xs := by
  induction xs with
  | nil => exact ⟨(by intro h;cases h),fun h => False.elim (Nat.not_lt_zero _ h)⟩
  | cons c cs ih =>
    rw [List.any_cons,Bool.or_eq_true,present_iff,ih,maximum]
    constructor
    · intro h
      cases h with
      | inl a => exact Nat.lt_of_lt_of_le a (Nat.le_max_left _ _)
      | inr b => exact Nat.lt_of_lt_of_le b (Nat.le_max_right _ _)
    · intro h
      change i < max c.items.length (maximum cs) at h
      rcases Nat.le_total c.items.length (maximum cs) with le|ge
      · rw [Nat.max_eq_right le] at h; exact .inr h
      · rw [Nat.max_eq_left ge] at h; exact .inl h

theorem all_iff {i : Nat} {xs : List Column} (nz : xs ≠ []) :
    xs.all (present i) = true ↔ i < minimum xs := by
  induction xs with
  | nil => contradiction
  | cons c cs ih =>
    rw [List.all_cons,Bool.and_eq_true,present_iff]
    cases cs with
    | nil => exact ⟨fun p => p.1,fun h => ⟨h,rfl⟩⟩
    | cons d ds =>
      rw [ih (by intro bad;cases bad),minimum]
      constructor
      · intro h
        change i < min c.items.length (minimum (d::ds))
        rcases Nat.le_total c.items.length (minimum (d::ds)) with le|ge
        · rw [Nat.min_eq_left le];exact h.1
        · rw [Nat.min_eq_right ge];exact h.2
      · intro h
        exact ⟨Nat.lt_of_lt_of_le h (Nat.min_le_left _ _),
          Nat.lt_of_lt_of_le h (Nat.min_le_right _ _)⟩

theorem min_le_max (xs : List Column) : minimum xs ≤ maximum xs := by
  cases xs with
  | nil => exact Nat.le_refl _
  | cons c cs =>
    rw [maximum]
    cases cs with
    | nil => exact Nat.le_max_left _ _
    | cons d ds => exact Nat.le_trans (Nat.min_le_left _ _) (Nat.le_max_left _ _)

theorem active_iff {i xs} : active i [] xs = true ↔ i < maximum xs := any_iff

theorem row_below {i xs} (mode : Mode) (early : i < minimum xs) :
    (step mode i xs).verdict = .row (xs.map (read i)) := by
  have nz : xs ≠ [] := by intro h;cases h;exact Nat.not_lt_zero _ early
  have has := active_iff.mpr (Nat.lt_of_lt_of_le early (min_le_max xs))
  rw [step,scan_outcome,outcome,ite_eq_left has,ite_eq_left (Or.inr ((all_iff nz).mpr early))]

theorem padded_below {i xs} (early : i < maximum xs) :
    (step .longest i xs).verdict = .row (xs.map (read i)) := by
  rw [step,scan_outcome,outcome,ite_eq_left (active_iff.mpr early),ite_eq_left (Or.inl rfl)]

theorem at_end {i xs} (mode : Mode) (late : maximum xs ≤ i) :
    (step mode i xs).verdict = .done := by
  have stopped : ¬ active i [] xs = true :=
    fun h => Nat.not_lt_of_ge late (active_iff.mp h)
  rw [step,scan_outcome,outcome,ite_eq_right stopped]

theorem at_gap {i xs} (short : minimum xs ≤ i) (live : i < maximum xs) :
    (step .shortest i xs).verdict = .done ∧ (step .strict i xs).verdict = .mismatch := by
  have nz : xs ≠ [] := by intro h;cases h;exact Nat.not_lt_zero _ live
  have exhausted : ¬ xs.all (present i) = true :=
    fun h => Nat.not_lt_of_ge short ((all_iff nz).mp h)
  have has := active_iff.mpr live
  constructor
  · rw [step,scan_outcome,outcome,ite_eq_left has,
      ite_eq_right (not_or_intro (by intro bad;cases bad) exhausted)]
    rfl
  · rw [step,scan_outcome,outcome,ite_eq_left has,
      ite_eq_right (not_or_intro (by intro bad;cases bad) exhausted)]
    rfl

theorem shortest_end (xs : List Column) :
    (step .shortest (minimum xs) xs).verdict = .done := by
  rcases Nat.lt_or_ge (minimum xs) (maximum xs) with live|finished
  · exact (at_gap (Nat.le_refl _) live).1
  · exact at_end _ finished

theorem strict_end (xs : List Column) :
    (step .strict (minimum xs) xs).verdict =
      if minimum xs = maximum xs then .done else .mismatch := by
  split
  next eq => exact at_end _ (Nat.le_of_eq eq.symm)
  next ne => exact (at_gap (Nat.le_refl _) (Nat.lt_of_le_of_ne (min_le_max _) ne)).2

end Dense

end JsProof.Objects.Iteration.Zip
