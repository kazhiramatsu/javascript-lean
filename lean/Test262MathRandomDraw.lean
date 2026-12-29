import Test262MathDualInteger
import Test262Source

/-!
Math.random may return any positive-sign Number in the half-open interval from positive zero to one. The value guard checks upper and lower bounds. Distribution and independence play no role in a universal safety claim.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.MathRandom
open JsProof.Values
open Compound.ArithmeticNumber (sum)

def throws (x : Number) := x.lt .posZero || x.ge (.ofInt 1)

def admissible : Number → Bool
  | .nan => false
  | .signed s m => !s && decide (m.val < 4607182418800017408)

def Sample (x : Number) : Prop :=
  (∃ m, x = .signed false m) ∧ x.ge .posZero = true ∧ x.lt (.ofInt 1) = true

theorem admissible_iff (x : Number) : admissible x = true ↔ Sample x := by
  constructor
  · intro ok
    cases x with
    | nan => cases ok
    | signed s m =>
      cases s with
      | true => cases ok
      | false =>
        have hi : m.val < 4607182418800017408 := of_decide_eq_true ok
        exact ⟨⟨m,rfl⟩,
          (Number.ge_iff _ _).mpr ⟨(by intro h; cases h),by decide,Int.natCast_nonneg _⟩,
          (Number.lt_iff _ _).mpr ⟨(by intro h; cases h),by decide,Int.ofNat_lt.mpr hi⟩⟩
  · rintro ⟨⟨m,rfl⟩,_,upper⟩
    have hi := ((Number.lt_iff _ _).mp upper).2.2
    exact decide_eq_true (Int.ofNat_lt.mp hi)

theorem Sample.finite (ok : Sample x) : x.isFinite = true := by
  apply (Number.finite_between x).mpr
  exact ⟨Number.lt_of_lt_of_le (by decide : Number.negInfinity.lt .posZero = true) ok.2.1,
    Number.lt_trans ok.2.2 (by decide)⟩

theorem Sample.notNaN (ok : Sample x) : x.sameValue .nan = false := by
  apply Bool.eq_false_iff.mpr
  exact fun h => ((Number.lt_iff _ _).mp ok.2.2).1 ((Number.sameValue_iff _ _).mp h)

theorem Sample.guard (ok : Sample x) :
    x.lt .posZero = false ∧ x.ge (.ofInt 1) = false := by
  constructor
  · apply Bool.eq_false_iff.mpr
    intro h
    exact Int.not_lt_of_ge ((Number.ge_iff _ _).mp ok.2.1).2.2 ((Number.lt_iff _ _).mp h).2.2
  · apply Bool.eq_false_iff.mpr
    intro h
    exact Int.not_le_of_gt ((Number.lt_iff _ _).mp ok.2.2).2.2 ((Number.ge_iff _ _).mp h).2.2

def Ranged (stream : Nat → Number) : Prop := ∀ n, Sample (stream n)

theorem ranged_zero : Ranged (fun _ => .posZero) :=
  fun _ => (admissible_iff _).mp rfl

end JsProof.Test262.MathRandom
