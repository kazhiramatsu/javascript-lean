import ObjectTemporalOptionOrder

/-!
Temporal §14.5.2.3, GetRoundingIncrementOption, on undefined or Number.
Use the exact finite magnitude in units of the smallest subnormal. A
nonfinite Number fails before the bounded integer check. In particular,
NaN cannot be normalized to zero by ToIntegerOrInfinity here.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.Increment
open Values (Number)

def whole (neg : Bool) (size : Nat) : Int :=
  let q := (size / 2^1074 : Nat)
  if neg then -(q : Int) else (q : Int)

def truncate (x : Number) : Option Int := do
  let (neg,size) ← x.finiteUnits
  return whole neg size

def bound (z : Int) : Option Nat :=
  if 1 ≤ z ∧ z ≤ 1000000000 then some z.toNat else none

def read : Option Number → Option Nat
  | none => some 1
  | some x => (truncate x).bind bound

inductive Evaluates : Option Number → Option Nat → Prop where
  | missing : Evaluates none (some 1)
  | nonfinite {x} : Number.finiteUnits x = none → Evaluates (some x) none
  | low {x neg u} : x.finiteUnits = some (neg,u) → whole neg u < 1 → Evaluates (some x) none
  | high {x neg u} : x.finiteUnits = some (neg,u) → 1000000000 < whole neg u → Evaluates (some x) none
  | valid {x neg u} : x.finiteUnits = some (neg,u) → 1 ≤ whole neg u →
      whole neg u ≤ 1000000000 → Evaluates (some x) (some (whole neg u).toNat)

theorem finite {x : Number} {neg u} (h : x.finiteUnits = some (neg,u)) :
    read (some x) = bound (whole neg u) := by simp [read,truncate,h]

theorem derivation (value : Option Number) : Evaluates value (read value) := by
  cases value with
  | none => exact .missing
  | some x =>
    cases h : x.finiteUnits with
    | none =>
      have err : read (some x) = none := by simp [read,truncate,h]
      rw [err]
      exact .nonfinite h
    | some pair =>
      obtain ⟨neg,u⟩ := pair
      rw [finite h,bound]
      split
      · next ok => exact .valid h ok.1 ok.2
      · next bad =>
        by_cases low : whole neg u < 1
        · exact .low h low
        · exact .high h (by omega)

theorem read_iff {x result} : read x = result ↔ Evaluates x result := by
  constructor
  · rintro rfl
    exact derivation x
  · intro h
    cases h with
    | missing => rfl
    | nonfinite hx => simp [read,truncate,hx]
    | low hx hlt => rw [finite hx,bound,ite_eq_right (by omega)]
    | high hx hgt => rw [finite hx,bound,ite_eq_right (by omega)]
    | valid hx hle hge => rw [finite hx,bound,ite_eq_left ⟨hle,hge⟩]

theorem Evaluates.unique {x a b} (ha : Evaluates x a) (hb : Evaluates x b) : a = b :=
  (read_iff.mpr ha).symm.trans (read_iff.mpr hb)

theorem within {x n} (accepted : read x = some n) : 1 ≤ n ∧ n ≤ 1000000000 := by
  cases read_iff.mp accepted with
  | missing => exact ⟨Nat.le_refl _, by decide⟩
  | valid _ lo hi => omega

theorem accepts_exactly {x : Number} :
    (∃ n, read (some x) = some n) ↔
    ∃ u, x.finiteUnits = some (false,u) ∧ 2^1074 ≤ u ∧ u < 1000000001 * 2^1074 := by
  have pos : 0 < 2^1074 := Nat.pow_pos (by decide)
  constructor
  · rintro ⟨n,r⟩
    cases read_iff.mp r with
    | @valid _ neg u hx lo hi =>
      cases neg
      · unfold whole at lo hi
        simp only [Bool.false_eq_true,ite_false] at lo hi
        refine ⟨u,hx,?_,?_⟩
        · have h := (Nat.le_div_iff_mul_le pos).mp (show 1 ≤ u / 2^1074 by omega)
          rwa [Nat.one_mul] at h
        · exact (Nat.div_lt_iff_lt_mul pos).mp (by omega)
      · simp only [whole,ite_true] at lo
        omega
  · rintro ⟨u,hx,lo,hi⟩
    have min : 1 ≤ u / 2^1074 := (Nat.le_div_iff_mul_le pos).mpr (by rwa [Nat.one_mul])
    have max := (Nat.div_lt_iff_lt_mul pos).mpr hi
    refine ⟨_,read_iff.mpr (.valid hx ?_ ?_)⟩ <;> simp only [whole,Bool.false_eq_true,ite_false] <;> omega

end JsProof.Objects.Temporal.Increment
