import Test262CompoundNumbers
import Test262FunctionAliasParse

/-!
Binary64 operations around the callback. Inputs to subtraction may include NaN, infinities and signed zeros. Division is by a checked fixed, finite, nonzero Number. The result is always a Number and cannot throw, independently of numerical accuracy.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SineClosure
open Values (Text Number)
open Compound.ArithmeticNumber (sum quotient)
open GeneratorMeta (unpack repack)
open NumberOps (numerator scale scale_pos)

/-- The four digits of .0001 and .5 in ordinary decimal syntax.
Machine constants are validated against the exact rounding routine. -/
def delta := Number.fromMagnitude false 0x3f1a36e2eb1c432d
def half := Number.fromMagnitude false 0x3fe0000000000000

theorem rounded :
    Decimal.ofParts false 1 (-4) = some delta ∧
    Decimal.ofParts false 5 (-1) = some half := ⟨by kernel_rfl,by kernel_rfl⟩

theorem units {x : Number} (finite : x.isFinite = true) :
    ∃ n, numerator (.number x) = some n := by
  have yes := (NumberOps.isFinite_numerator (.number x)).mp finite
  cases h : numerator (.number x) <;> rw [h] at yes
  · cases yes
  · exact ⟨_,rfl⟩

theorem add_finite {x y : Number} (a : x.isFinite = true) (b : y.isFinite = true) :
    ∃ z, ObjectBox.numeric false x y = some z := by
  obtain ⟨p,hp⟩ := units a
  obtain ⟨q,hq⟩ := units b
  let negative := decide (p+q < 0) || ((p+q).natAbs == 0 && ObjectBox.sign x && ObjectBox.sign y)
  obtain ⟨z,hz⟩ := Decimal.ofRatio_total negative (p+q).natAbs scale_pos
  exact ⟨_,repack hp (repack hq hz)⟩

theorem add_total (x y : Number) : ∃ z, sum x y = some z := by
  by_cases nan : (x.isNaN || y.isNaN) = true
  · exact ⟨.nan,by rw [sum,ite_eq_left nan]; rfl⟩
  by_cases left : (!x.isFinite) = true
  · by_cases pair : (!y.isFinite && ObjectBox.sign x != ObjectBox.sign y) = true
    · exact ⟨.nan,by rw [sum,ite_eq_right nan,ite_eq_left left,ite_eq_left pair];rfl⟩
    · exact ⟨x,by rw [sum,ite_eq_right nan,ite_eq_left left,ite_eq_right pair];rfl⟩
  by_cases right : (!y.isFinite) = true
  · exact ⟨y,by rw [sum,ite_eq_right nan,ite_eq_right left,ite_eq_left right];rfl⟩
  have a : x.isFinite = true :=
    by cases h : x.isFinite <;> first | rfl | exact False.elim (left (by rw [h];rfl))
  have b : y.isFinite = true :=
    by cases h : y.isFinite <;> first | rfl | exact False.elim (right (by rw [h];rfl))
  obtain ⟨z,hz⟩ := add_finite a b
  exact ⟨z,by rw [sum,ite_eq_right nan,ite_eq_right left,ite_eq_right right,hz]⟩

theorem delta_positive :
    ∃ n, numerator (.number delta) = some n ∧ 0 < n.natAbs := by
  refine ⟨_,rfl,?_⟩
  decide

theorem divide_total (x : Number) : ∃ z, quotient x delta = some z := by
  by_cases nan : (x.isNaN || delta.isNaN) = true
  · exact ⟨.nan,by rw [quotient,ite_eq_left nan]; rfl⟩
  by_cases left : (!x.isFinite) = true
  · refine ⟨if !delta.isFinite then Number.nan else Compound.ArithmeticNumber.infinity (ObjectBox.sign x != ObjectBox.sign delta),?_⟩
    rw [quotient,ite_eq_right nan]
    dsimp only
    rw [ite_eq_left left]
    rfl
  have finite : x.isFinite = true := by
    cases h : x.isFinite
    · exact False.elim (left (by rw [h]; rfl))
    · rfl
  obtain ⟨n,hn⟩ := units finite
  obtain ⟨d,hd,pos⟩ := delta_positive
  obtain ⟨z,hz⟩ := Decimal.ofRatio_total (ObjectBox.sign x != ObjectBox.sign delta) n.natAbs pos
  refine ⟨z,?_⟩
  rw [quotient,ite_eq_right nan]
  dsimp only
  rw [ite_eq_right left]
  exact repack hn (repack hd hz)

def difference (x y : Number) : Option Number := sum x y.negate

theorem difference_total (x y : Number) : ∃ z, difference x y = some z :=
  add_total _ _

end JsProof.Test262.SineClosure
