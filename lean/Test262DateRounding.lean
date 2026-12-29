import Test262ObjectBoxNumbers
import ObjectAssignPlan

/-!
A finite addition or product proceeds from the operands' exact signed
multiples of 2^(-1074) to one nearest-even binary64 result. Signed
zeros in sums and products use the operator's own sign rule.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.DateRounding
open Values
open Objects.Assign (bind_some_iff)
open NumberOps (numerator scale)
open ObjectBox (sign numeric)

def negativeSum (a b : Number) (s : Int) :=
  decide (s < 0) || (s.natAbs == 0 && sign a && sign b)

def Product (a b c : Number) : Prop :=
  ∃ x y, numerator (.number a) = some x ∧ numerator (.number b) = some y ∧
    Decimal.Rounded (sign a != sign b) (x.natAbs * y.natAbs) (scale * scale) c

def Addition (a b c : Number) : Prop :=
  ∃ x y, numerator (.number a) = some x ∧ numerator (.number b) = some y ∧
    Decimal.Rounded (negativeSum a b (x+y)) (x+y).natAbs scale c

theorem product {a b c} (ok : numeric true a b = some c) : Product a b c := by
  unfold numeric at ok
  obtain ⟨x,l,ok⟩ := bind_some_iff.mp ok
  obtain ⟨y,r,ok⟩ := bind_some_iff.mp ok
  rw [ite_eq_left rfl] at ok
  refine ⟨x,y,l,r,?_⟩
  exact (Decimal.ofRatio_iff (sign a != sign b) (x.natAbs * y.natAbs) (scale * scale) c).mp ok

theorem addition {a b c} (ok : numeric false a b = some c) : Addition a b c := by
  unfold numeric at ok
  obtain ⟨x,l,ok⟩ := bind_some_iff.mp ok
  obtain ⟨y,r,ok⟩ := bind_some_iff.mp ok
  rw [ite_eq_right (by decide : ¬ false = true)] at ok
  refine ⟨x,y,l,r,?_⟩
  exact (Decimal.ofRatio_iff (negativeSum a b (x+y)) (x+y).natAbs scale c).mp ok

end JsProof.Test262.DateRounding
