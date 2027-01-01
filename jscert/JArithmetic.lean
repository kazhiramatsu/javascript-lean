import Test262CompoundNumbers

/-!
A total interface to the five binary64 operations used by JsNumber
and by compound assignments. The Test262 arithmetic also supports
partial operators. Restricting this interface to these five operations
lets us prove that decoding and rounding always return a Number.

The Coq file JsNumber.v:51–62 gives nearest-even for addition,
multiplication and division, and abstract parameters for subtraction
and remainder. We instantiate all five with the Test262 model. This
does not assert equality with Lean's Float.Model or a proof about Flocq.
-/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
set_option maxRecDepth 16000

namespace JsProof.JSCert.ExactArithmetic
open Values Test262
open Test262.Compound.ArithmeticNumber (run sum product quotient remainder)
open Test262.NumberOps (numerator scale scale_pos)
open Objects.Compound (Binary)

inductive Enabled : Binary → Prop where
  | add : Enabled .add
  | sub : Enabled .sub
  | mul : Enabled .mul
  | div : Enabled .div
  | mod : Enabled .mod

variable {x y : Number} {d : Int} {b : Binary}

theorem fraction (h : x.isFinite = true) : ∃ n, numerator (.number x) = some n :=
  Option.isSome_iff_exists.mp ((NumberOps.isFinite_numerator (.number x)).mp h)

theorem positive (h : numerator (.number y) = some d) (nonzero : y.isZero = false) :
    0 < d.natAbs := by
  cases y with
  | nan => cases h
  | signed neg m =>
    simp only [numerator, Number.finiteUnits] at h
    split at h
    · simp only [Option.map_some, Option.some.injEq] at h
      have pos : 0 < m.val := by
        rw [Number.isZero,decide_eq_false_iff_not] at nonzero
        exact Nat.pos_of_ne_zero nonzero
      have mag := (Binary64.units_lt 0 m.val).mpr pos
      change 0 < Binary64.units m.val at mag
      subst d
      cases neg <;> simpa [Binary64.signedCode] using mag
    · cases h

theorem finite_numeric (hx : x.isFinite = true) (hy : y.isFinite = true) (times : Bool) :
    ∃ n, ObjectBox.numeric times x y = some n := by
  obtain ⟨u,l⟩ := fraction hx
  obtain ⟨v,r⟩ := fraction hy
  rw [ObjectBox.numeric,l,r]
  cases times with
  | false => exact Decimal.ofRatio_total _ _ scale_pos
  | true =>
    obtain ⟨n,ratio⟩ := Decimal.ofRatio_total (ObjectBox.sign x != ObjectBox.sign y)
      (u.natAbs * v.natAbs) (Nat.mul_pos scale_pos scale_pos)
    simp only [bind,Option.bind,↓reduceIte,ratio]
    exact ⟨n,rfl⟩

theorem sum_total (x y : Number) : ∃ n, sum x y = some n := by
  rw [sum]
  split
  · exact ⟨_,rfl⟩
  next =>
    cases hx : x.isFinite with
    | false =>
      simp only [Bool.not_false,↓reduceIte]
      split <;> exact ⟨_,rfl⟩
    | true =>
      cases hy : y.isFinite with
      | false => exact ⟨_,rfl⟩
      | true => exact finite_numeric hx hy false

theorem product_total (x y : Number) : ∃ n, product x y = some n := by
  rw [product]
  split
  · exact ⟨_,rfl⟩
  next =>
    cases hx : x.isFinite <;> cases hy : y.isFinite
    all_goals try exact finite_numeric hx hy true
    all_goals simp only [Bool.not_false,Bool.not_true,Bool.true_or,Bool.or_true,↓reduceIte]
    all_goals split <;> exact ⟨_,rfl⟩

theorem quotient_total (x y : Number) : ∃ n, quotient x y = some n := by
  rw [quotient]
  split
  · exact ⟨_,rfl⟩
  next =>
    cases hx : x.isFinite
    · exact ⟨_,rfl⟩
    next =>
      cases hy : y.isFinite
      · exact ⟨_,rfl⟩
      next =>
        cases nz : y.isZero
        · obtain ⟨n,l⟩ := fraction hx
          obtain ⟨d,r⟩ := fraction hy
          rw [l,r]
          exact Decimal.ofRatio_total _ _ (positive r nz)
        · exact ⟨_,rfl⟩

theorem remainder_total (x y : Number) : ∃ n, remainder x y = some n := by
  rw [remainder]
  cases hx : x.isFinite
  · exact ⟨_,rfl⟩
  next =>
    cases nan : y.isNaN <;> cases nz : y.isZero
    all_goals try exact ⟨_,rfl⟩
    cases hy : y.isFinite <;> cases empty : x.isZero
    all_goals try exact ⟨_,rfl⟩
    obtain ⟨n,l⟩ := fraction hx
    obtain ⟨d,r⟩ := fraction hy
    rw [l,r]
    exact Decimal.ofRatio_total _ _ scale_pos

theorem run_total (allowed : Enabled b) (x y : Number) :
    (run x y b).isSome = true := by
  apply Option.isSome_iff_exists.mpr
  cases allowed with
  | add => exact sum_total x y
  | sub => exact sum_total x y.negate
  | mul => exact product_total x y
  | div => exact quotient_total x y
  | mod => exact remainder_total x y

def evaluate (allowed : Enabled b) (x y : Number) : Number :=
  (run x y b).get (run_total allowed x y)

theorem evaluated (allowed : Enabled b) (x y : Number) :
    run x y b = some (evaluate allowed x y) :=
  (Option.some_get (run_total allowed x y)).symm

end JsProof.JSCert.ExactArithmetic
