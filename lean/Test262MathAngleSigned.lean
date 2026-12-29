import Test262MathNaNMatrix

/-!
Exact atan2 boundaries. A finite y with x = positive infinity or a signed zero y with positive x yields zero with the sign bit of y. No implementation-approximated angle is used.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.MathAngle
open JsProof.Values JsProof.Objects
open MathNaN (array Put Own)


theorem sign (negative : Bool) (m : Fin (Binary64.infinity+1)) :
    ObjectBox.sign (.signed negative m) = negative :=
  (Binary64.pack_fields negative (Nat.lt_trans m.isLt
    (show Binary64.infinity+1 < Binary64.signBit from by decide))).1

theorem limit (negative : Bool) (m : Fin (Binary64.infinity+1))
    (finite : m.val < Binary64.infinity) :
    MathExact.angle (.signed negative m) .posInfinity = some (.signed negative 0) := by
  by_cases zero : m.val = 0
  · have val : m = 0 := Fin.ext zero
    subst m
    rfl
  · have nonzero : (Number.signed negative m).isZero = false := decide_eq_false zero
    have small : (Number.signed negative m).isFinite = true := decide_eq_true finite
    rw [MathExact.angle,nonzero,small,sign]
    cases negative <;> rfl

theorem horizontal (negative : Bool) (positive : x.gt Number.posZero = true) :
    MathExact.angle (.signed negative 0) x = some (.signed negative 0) := by
  have numeric : x.isNaN = false := by
    cases x with
    | nan => cases positive
    | signed => rfl
  rw [MathExact.angle,numeric,positive]
  rfl

structure Evaluated (y x expected : Number) : Prop where
  ordered : ∀ (S : Type) (ops : Strings.Ops S) (h : Heap S),
    MathGather.Prefix ops h (MathGather.values [y,x]) [y,x] h
  answer : MathExact.angle y x = some expected
  branch : MathExact.Computes [y,x] .atan2 expected

theorem evaluated_iff : MathExact.angle y x = some n ↔ Evaluated y x n :=
  ⟨fun ok => ⟨fun _ ops h => MathGather.numbers ops h _,ok,
    .atan2 (MathExact.angle_rule ok)⟩,fun p => p.answer⟩

theorem zero_sign (negative : Bool) : (Number.signed negative 0).negate.sameValue
    (.signed negative 0) = false := by
  cases negative <;> rfl

end JsProof.Test262.MathAngle
