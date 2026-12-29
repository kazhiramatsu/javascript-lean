import Test262MathDualCeil
import Test262MathDualTenth

/-!
The loop carries the previous x into the terminal test. Every successful test is followed by the rounded division, both method calls, SameValue, and one exactly representable increment. The proof is by induction on the mathematical distance to the endpoint.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.MathDual
open JsProof.Values JsProof.Objects
open Compound.ArithmeticNumber (sum quotient)
open NumberOps (numerator scale)


structure Iteration (direct : Bool) (i : Int) : Prop where
  source : (Number.ofInt i).finiteUnits = some (decide (i < 0),i.natAbs*2^1074)
  division : quotient (.ofInt i) (.ofInt 10) = some (tenth i)
  exact : Decimal.Rounded (decide (i < 0)) i.natAbs 10 (tenth i)
  assertion : Compared direct (tenth i)
  update : sum (.ofInt i) (.ofInt 1) = some (.ofInt (i+1))

theorem iteration (direct : Bool) (a : Small i) (b : Small (i+1)) :
    Iteration direct i := ⟨Number.int_exact a,divided a,rounded i,compared _ _,exact_add a (by decide) b⟩

inductive Walk (direct : Bool) (limit : Int) :
    Int → Option Number → Nat → Option Number → Prop
  | stop : (Number.ofInt i).lt (.ofInt limit) = false → Walk direct limit i old 0 old
  | step : (Number.ofInt i).lt (.ofInt limit) = true → Iteration direct i →
      Walk direct limit (i+1) (some (tenth i)) n last →
      Walk direct limit i old (n+1) last

theorem Walk.unique (a : Walk direct limit i old n x) (b : Walk direct limit i old m y) :
    n = m ∧ x = y := by
  induction a generalizing m y with
  | stop test =>
    cases b with
    | stop => exact ⟨rfl,rfl⟩
    | step yes => rw [test] at yes; cases yes
  | step test _ _ ih =>
    cases b with
    | stop no => rw [test] at no; cases no
    | step _ _ rest =>
      obtain ⟨rfl,rfl⟩ := ih rest
      exact ⟨rfl,rfl⟩

def last (limit : Int) (old : Option Number) : Nat → Option Number
  | 0 => old
  | _ + 1 => some (tenth (limit-1))

theorem walk (direct : Bool) (n : Nat) (old : Option Number)
    (lower : -((2^53:Nat):Int) ≤ i) (upper : limit ≤ ((2^53:Nat):Int))
    (done : i + (n:Int) = limit) : Walk direct limit i old n (last limit old n) := by
  have between : i ≤ limit := done ▸ Int.le_add_of_nonneg_right (Int.natCast_nonneg n)
  have bound := within lower (Int.le_trans between upper)
  have finalBound := within (Int.le_trans lower between) upper
  induction n generalizing i old with
  | zero =>
    have same : i = limit := by rw [Int.natCast_zero,Int.add_zero] at done; exact done
    subst i
    apply Walk.stop
    rw [Number.int_lt finalBound finalBound,decide_eq_false (Int.lt_irrefl _)]
  | succ n ih =>
    have test : i < limit := by
      rw [← done]
      exact Int.lt_add_of_pos_right _ (Int.natCast_pos.mpr (Nat.succ_pos n))
    have entered := (Int.lt_iff_add_one_le).mp test
    have left := Int.le_add_one lower
    have right := Int.le_trans entered upper
    have next : i+1+(n:Int) = limit := by
      rw [Int.natCast_succ,← Int.add_assoc] at done
      rw [Int.add_right_comm i]
      exact done
    refine .step ((Number.int_lt bound finalBound).trans (decide_eq_true test))
      (iteration _ bound (within left right)) ?_
    have rest := ih (some (tenth i)) left next entered (within left right)
    have eq : last limit (some (tenth i)) n = last limit old (n+1) := by
      cases n with
      | zero =>
        rw [Int.natCast_zero,Int.add_zero] at next
        rw [← next,last,last,Int.add_sub_cancel]
      | succ => rfl
    rw [eq] at rest
    exact rest

end JsProof.Test262.MathDual
