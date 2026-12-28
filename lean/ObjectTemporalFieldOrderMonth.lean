import ObjectTemporalObservedReads
import ObjectTemporalISO

/-!
ParseMonthCode recognizes the MonthCode grammar before the calendar
is known. CalendarResolveFields for ISO 8601 subsequently excludes
leap months and numbers above twelve. A failure at the second step
can be separated from a malformed input at the first.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 22000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.FieldOrder
open Objects.Temporal.Observed
open Objects.Temporal.Options (Field Step Group Measure ascii)
open Values (Number Text)

structure Code where
  number : Nat
  leap : Bool
  deriving Repr, DecidableEq, Lean.ToExpr

def digits (a b : Nat) (leap : Bool) : Option Code :=
  if 48 ≤ a ∧ a ≤ 57 ∧ 48 ≤ b ∧ b ≤ 57 then
    let n := (a-48)*10 + (b-48)
    if leap || decide (n ≠ 0) then some ⟨n,leap⟩ else none
  else none

def parseCode : Text → Option Code
  | [77,a,b] => digits a b false
  | [77,a,b,76] => digits a b true
  | _ => none

def Code.iso (c : Code) : Option Nat :=
  if c.leap || decide (12 < c.number) then none else some c.number

variable {a b : Nat} {s : Text} {c : Code} {leap : Bool}

theorem digits_ok (h : digits a b leap = some c) :
    c.number < 100 ∧ (c.leap = false → 0 < c.number) := by
  unfold digits at h
  split at h
  · rename_i valid
    dsimp only at h
    split at h
    · rename_i nz
      cases h
      rw [Bool.or_eq_true,decide_eq_true_eq] at nz
      dsimp only
      constructor
      · have left : a - 48 ≤ 9 := Nat.sub_le_sub_right valid.2.1 48
        have right : b - 48 ≤ 9 := Nat.sub_le_sub_right valid.2.2.2 48
        exact Nat.lt_of_le_of_lt
          (Nat.add_le_add (Nat.mul_le_mul_right 10 left) right) (by decide)
      · intro plain
        cases nz with
        | inl yes => rw [plain] at yes; cases yes
        | inr pos => exact Nat.pos_of_ne_zero pos
    · cases h
  · cases h

theorem parsed (h : parseCode s = some c) :
    c.number < 100 ∧ (c.leap = false → 0 < c.number) := by
  unfold parseCode at h
  split at h
  · exact digits_ok h
  · exact digits_ok h
  · cases h

theorem leap_rejected (h : c.leap = true) : c.iso = none := by
  simp [Code.iso,h]

theorem iso_iff {m : Nat} (h : parseCode s = some c) :
    c.iso = some m ↔ c.leap = false ∧ c.number = m ∧ 1 ≤ m ∧ m ≤ 12 := by
  have pos := (parsed h).2
  cases flag : c.leap with
  | true => simp [Code.iso,flag]
  | false =>
    have lower := pos flag
    unfold Code.iso
    by_cases high : 12 < c.number
    · rw [ite_eq_left (by simp [high])]
      constructor
      · intro eq; cases eq
      · intro rhs; exact False.elim (Nat.not_lt_of_le (rhs.2.1.symm ▸ rhs.2.2.2) high)
    · rw [ite_eq_right (by simp [flag,high])]
      constructor
      · intro eq
        cases eq
        exact ⟨rfl,rfl,lower,Nat.le_of_not_gt high⟩
      · intro rhs; exact congrArg some rhs.2.1

end JsProof.Objects.Temporal.FieldOrder
