import JSourceOrder

/-! JsPreliminary.v:98–110. The finite path of ToInteger computes
sign(x) * floor(abs(x)). Only products by ±1 are needed. Stating those
two requirements separately keeps the Flocq multiplication assumption
visible. The sign operation is unconstrained on zero and NaN. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
set_option Elab.async false
set_option exponentiation.threshold 4096

namespace JsProof.JSCert.Source
open Concrete

open Values Typed
variable {N : Type} {ext : External N} {rep : Encoding N}

/-- Nonnegative magnitude retaining the exact binary64 exponent and fraction. -/
def magnitude : Number → Number
  | .nan => .nan
  | .signed _ m => .signed false m

def unitSign (negative : Bool) : Number :=
  if negative then (Number.ofNat 1).negate else Number.ofNat 1

def magnitudeFloor (x : Number) := Number.ofNat (truncated x).natAbs

structure IntegerParts (ext : External N) (rep : Encoding N) : Prop extends Limits ext rep where
  sign (x : N) : (rep.number x).isFinite = true → (rep.number x).isZero = false →
    rep.number (ext.sign x) = unitSign (Binary64.negative (rep.number x).bits)
  abs (x : N) : (rep.number x).isFinite = true →
    rep.number (ext.absolute x) = magnitude (rep.number x)
  floor (x : N) : (rep.number x).isFinite = true → Binary64.negative (rep.number x).bits = false →
    rep.number (ext.floor x) = magnitudeFloor (rep.number x)
  product (s a : N) (b : Bool) : rep.number s = unitSign b →
    rep.number (ext.mult s a) = if b then (rep.number a).negate else rep.number a

def integerValue (n : Number) :=
  if n.isNaN then Number.posZero
  else if !n.isFinite then n
  else
    let i := truncated n
    if i == 0 && Binary64.negative n.bits then Number.negZero else Number.ofInt i

theorem integerKernel (rep : Encoding N) (n : N) :
    (F.convert_number_to_integer_1 (asNum rep n)).val = num (integerValue (rep.number n)) := by
  change op {} "convert_number_to_integer" [num (rep.number n)] = _
  simp only [op,num,T.ok,List.all_cons,List.all_nil]
  rfl

theorem packedSign (b : Bool) (m : Fin (Binary64.infinity + 1)) :
    Binary64.negative (Number.signed b m).bits = b :=
  (Binary64.pack_fields b
    (Nat.lt_of_le_of_lt (Nat.le_of_lt_succ m.isLt)
     (by decide : Binary64.infinity < Binary64.signBit))).1

theorem magnitudeFinite {x : Number} (hf : x.isFinite = true) :
    (magnitude x).isFinite = true ∧ Binary64.negative (magnitude x).bits = false := by
  cases x with
  | nan => contradiction
  | signed b m => exact ⟨hf, packedSign false m⟩

theorem signedInteger (b : Bool) (k : Nat) :
    (if b then (Number.ofNat k).negate else Number.ofNat k) =
      (if Binary64.signedCode b k == 0 && b then Number.negZero
       else Number.ofInt (Binary64.signedCode b k)) := by
  cases b <;> cases k
  · rfl
  · rfl
  · rfl
  · rfl

theorem decomposed {x : Number} (hf : x.isFinite = true) :
    (if Binary64.negative x.bits then (magnitudeFloor (magnitude x)).negate
     else magnitudeFloor (magnitude x)) = integerValue x := by
  have notNaN := mt (Number.isNaN_iff x).mp ((Number.isFinite_iff x).mp hf).1
  rw [integerValue,ite_eq_right notNaN,hf]
  cases x with
  | nan => contradiction
  | signed b m =>
    have hm : m.val < Binary64.infinity := of_decide_eq_true hf
    simp only [magnitudeFloor,magnitude,truncated,Number.finiteUnits,hm,
      packedSign,↓reduceIte,Bool.not_true,Bool.false_eq_true]
    exact signedInteger b _

theorem integerAgreement [DecidableEq N] (e : IntegerParts ext rep) (n : N) :
    integerValue (rep.number n) = rep.number (convert_number_to_integer ext n) := by
  rw [convert_number_to_integer]
  split
  · next h => rw [h,e.nan,e.zero]; rfl
  · next hn =>
    split
    · next special =>
      rcases special with h|h|h|h
      · rw [h,e.zero]; rfl
      · rw [h,e.neg_zero]; rfl
      · rw [h,e.infinity]; rfl
      · rw [h,e.minus]; rfl
    · next ordinary =>
      have hf := e.toLimits.finite.mpr
        (show n ≠ ext.nan ∧ n ≠ ext.infinity ∧ n ≠ ext.neg_infinity from
          ⟨hn,fun z => ordinary (.inr (.inr (.inl z))),fun z => ordinary (.inr (.inr (.inr z)))⟩)
      have nz : (rep.number n).isZero = false := by
        rw [← Bool.not_eq_true,Number.isZero_iff,e.toConstants.pos,e.toConstants.neg]
        exact fun h => h.elim (fun z => ordinary (.inl z)) (fun z => ordinary (.inr (.inl z)))
      have mag := magnitudeFinite hf
      rw [← e.abs n hf] at mag
      rw [e.product _ _ _ (e.sign n hf nz),e.floor _ mag.1 mag.2,e.abs _ hf]
      exact (decomposed hf).symm

theorem toInteger [DecidableEq N] (e : IntegerParts ext rep) (x : N) :
    F.convert_number_to_integer_1 (asNum rep x) =
      asNum rep (convert_number_to_integer ext x) := by
  apply Subtype.ext
  rw [integerKernel,integerAgreement e]
  rfl

theorem primitiveInteger [DecidableEq N] (e : IntegerParts ext rep) (p : Prim N)
    (r : Reads ext rep p) :
    F.convert_number_to_integer_1 (F.convert_prim_to_number_1 (asPrim rep p)) =
      asNum rep (convert_primitive_to_integer ext p) := by
  rw [toNumber e.toNumerals p r,toInteger e]
  rfl

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.integerKernel
#print axioms JsProof.JSCert.Source.packedSign
#print axioms JsProof.JSCert.Source.magnitudeFinite
#print axioms JsProof.JSCert.Source.signedInteger
#print axioms JsProof.JSCert.Source.decomposed
#print axioms JsProof.JSCert.Source.integerAgreement
#print axioms JsProof.JSCert.Source.toInteger
#print axioms JsProof.JSCert.Source.primitiveInteger
