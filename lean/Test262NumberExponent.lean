import Test262ObjectBoxNumbers

/-!
The deterministic cases of Number::exponentiate, ECMA-262 (2025)
§6.1.6.1.3, steps 1–12. The final step requires a choice by the engine.
The common denominator is 2^1074, including for subnormal operands.
-/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096

namespace JsProof.Test262.NumberExponent
open Values
open ObjectBox (sign)
open NumberOps (numerator scale isInteger Exact)

-- Euclidean remainder is positive for negative odd integers too.
def odd (y : Number) : Bool :=
  match numerator (.number y) with
  | none => false
  | some n => decide (n % (2 * (scale : Int)) = (scale : Int))

theorem odd_iff (y : Number) :
    odd y = true ↔ ∃ k : Int, Exact (.number y) (1 + 2 * k) := by
  unfold odd Exact
  cases e : numerator (.number y) with
  | none =>
    constructor
    · intro h; cases h
    · rintro ⟨_,h⟩; cases h
  | some n =>
    change decide _ = true ↔ _
    rw [decide_eq_true_eq]
    constructor
    · intro h
      refine ⟨n / (2 * (scale : Int)),congrArg some ?_⟩
      rw [Int.add_mul,Int.one_mul,Int.mul_right_comm]
      have r := Int.emod_add_mul_ediv n (2 * (scale : Int))
      rw [h] at r
      exact r.symm
    · rintro ⟨k,h⟩
      rw [Option.some.inj h,Int.add_mul,Int.one_mul,Int.mul_right_comm,
        Int.add_mul_emod_self_left]
      exact Int.emod_eq_of_lt (by decide) (by decide)

def zero (neg : Bool) : Number := if neg then .negZero else .posZero
def infinity (neg : Bool) : Number := if neg then .negInfinity else .posInfinity

def boundary (x y : Number) : Number :=
  let neg := sign x && odd y
  if x.isZero == sign y then infinity neg else zero neg

def atInfinity (n : Int) (negative : Bool) : Number :=
  if n.natAbs = scale then .nan
  else if (decide (n.natAbs < scale)) == negative then .posInfinity
  else .posZero

def run (x y : Number) : Option Number :=
  if y.isNaN then some .nan
  else if y.isZero then some (.ofNat 1)
  else if x.isNaN then some .nan
  else if x.isZero || !x.isFinite then some (boundary x y)
  else if !y.isFinite then
    (numerator (.number x)).map fun n => atInfinity n (sign y)
  else if sign x && !isInteger (.number y) then some .nan
  else none

theorem zero_exponent {x y : Number} (h : y.isZero = true) : run x y = some (.ofNat 1) := by
  have n : y.isNaN = false := by cases y <;> first | rfl | cases h
  rw [run,n,h]
  rfl

theorem at_infinity {x y : Number} {n : Int}
    (xe : numerator (.number x) = some n) (nz : x.isZero = false)
    (inf : y.isFinite = false) (ny : y.isNaN = false) :
    run x y = some (atInfinity n (sign y)) := by
  have xf : x.isFinite = true := (NumberOps.isFinite_numerator (.number x)).mpr
    (by rw [xe]; rfl)
  have nx : x.isNaN = false := by cases x <;> first | rfl | cases xf
  have yz : y.isZero = false := by
    cases y with
    | nan => rfl
    | signed _ m =>
      change decide (m.val = 0) = false
      apply decide_eq_false
      intro zero
      change decide (m.val < Binary64.infinity) = false at inf
      rw [zero] at inf
      exact Bool.noConfusion (show true = false from inf)
  rw [run,ny,yz,nx,nz,xf,inf,xe]
  rfl

def Approximation (x y : Number) : Prop :=
  x.isFinite = true ∧ x.isZero = false ∧ y.isFinite = true ∧ y.isZero = false ∧
    (sign x = true → isInteger (.number y) = true)

theorem unsupported (x y : Number) : run x y = none ↔ Approximation x y := by
  constructor
  · intro h
    unfold run at h
    split at h
    · cases h
    split at h
    · cases h
    next hy =>
      split at h
      · cases h
      split at h
      · cases h
      next hx =>
        have h₁ : x.isZero = false ∧ x.isFinite = true := by
          cases a : x.isZero <;> cases b : x.isFinite <;> rw [a,b] at hx <;>
            first | exact ⟨rfl,rfl⟩ | exact False.elim (hx rfl)
        split at h
        · have has := (NumberOps.isFinite_numerator (.number x)).mp h₁.2
          cases e : numerator (.number x) with
          | none => rw [e] at has; cases has
          | some _ => rw [e] at h; cases h
        next hf =>
          split at h
          · cases h
          next he =>
            exact ⟨h₁.2,h₁.1,by cases a : y.isFinite <;> first | rfl | rw [a] at hf; exact False.elim (hf rfl),
              Bool.eq_false_iff.mpr hy,fun sx => by
                rw [sx] at he
                cases h : isInteger (.number y) <;> first | rfl | rw [h] at he; exact False.elim (he rfl)⟩
  · rintro ⟨xf,xz,yf,yz,integral⟩
    have nx : x.isNaN = false := by cases x <;> first | rfl | cases xf
    have ny : y.isNaN = false := by cases y <;> first | rfl | cases yf
    rw [run,ny,yz,nx,xz,xf,yf]
    cases sx : sign x with
    | false => rfl
    | true => rw [integral sx]; rfl

end JsProof.Test262.NumberExponent
