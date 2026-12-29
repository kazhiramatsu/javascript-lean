import Test262MathRoundShift
import Test262MathRoundHalf

/-!
Exact SameValue agreement of the two computations, including sign on zero. The regular region includes zero and excludes negative magnitudes smaller than six tenths.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.MathRound
open JsProof.Values
open Compound.ArithmeticNumber (sum quotient)
open MathIntegral (eval Rounded)
open MathDual (Small tenth)

def Compared (x : Number) : Prop :=
  ∃ y, sum x halfNumber = some y ∧
    Rounded .round x (eval .round x) ∧ Rounded .floor y (eval .floor y) ∧
    (eval .round x).sameValue (eval .floor y) = true

def valid (x : Number) : Bool :=
  match sum x halfNumber with
  | some y => (eval .round x).sameValue (eval .floor y)
  | none => false

theorem valid_iff (x : Number) : valid x = true ↔ Compared x := by
  unfold valid Compared
  cases eq : sum x halfNumber with
  | none =>
    refine ⟨fun h => (by cases h), ?_⟩
    rintro ⟨_,bad,_⟩
    cases bad
  | some y =>
    refine ⟨fun ok => ⟨y,rfl,(MathIntegral.eval_iff _ _ _).mp rfl,
        (MathIntegral.eval_iff _ _ _).mp rfl,ok⟩, ?_⟩
    rintro ⟨_,same,_,_,ok⟩
    cases same
    exact ok

theorem compared (bound : n ≤ 1000) (room : s = true → 6 ≤ n)
    (read : x.finiteUnits = some (s,inputUnits n)) : Compared x := by
  have close := input_close bound
  have step := sum_half read (fun a => close.large (room a))
  have bound' := shift_small s (close.small bound)
  have size : shift s (inputUnits n) < 256*Decimal.scale*1 := by
    rw [Nat.mul_one]
    exact bound'
  have after := finite s (by decide : 0 < 1) size
  apply (valid_iff x).mp
  rw [valid,step]
  change (eval .round x).sameValue (eval .floor (shiftedNumber _ _)) = true
  rw [Number.sameValue_iff]
  have initial := bias_eval true read
  rw [stable s bound room] at initial
  exact MathIntegral.unique_units initial (bias_eval false after)

theorem compare_tenth (bound : i.natAbs ≤ 1000) (room : i < 0 → 6 ≤ i.natAbs) :
    Compared (tenth i) := by
  have size : i.natAbs*Decimal.scale < 256*Decimal.scale*10 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right Decimal.scale bound) (by decide)
  exact compared bound (fun h => room (of_decide_eq_true h))
    (finite (decide (i < 0)) (by decide : 0 < 10) size)

end JsProof.Test262.MathRound
