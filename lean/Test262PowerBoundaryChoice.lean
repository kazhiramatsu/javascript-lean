import Test262GradualUnderflowLiteral
import Test262NumberExponent
import Test262NumberText

/-!
ECMA-262 16th edition §§4.4.1, 6.1.6.1.3 step 13 and 21.3.2.27. Every power call here reaches the implementation-approximated branch. Test the ideal values against a deterministic assignment differing only at exponent 971, by one adjacent binary64 rank. Ordinary products continue to use the specified binary64 rounding.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.PowerBoundary
open Values (Text Number)
open GradualUnderflow (magnitude ulpPower exact_power)
open GeneratorMeta (V key num unpack repack)
open AnnexProperty (allowed permit)

inductive Exponent where
  | low | high | scale
  deriving DecidableEq, Lean.ToExpr

def Exponent.n : Exponent → Nat
  | .low => 52
  | .high => 53
  | .scale => 971

abbrev Answer := Exponent → Number

def ideal (e : Exponent) := ulpPower (1074+e.n)

def below := Number.fromMagnitude false (magnitude (1074+971) - 1)

def adjacent : Answer
  | .scale => below
  | e => ideal e

theorem branch (e : Exponent) :
    NumberExponent.Approximation (.ofNat 2) (.ofNat e.n) := by
  apply (NumberExponent.unsupported ..).mp
  cases e <;> rfl

theorem power_value (e : Exponent) :
    (ideal e).finiteUnits = some (false,2^e.n * 2^1074) := by
  have bound : 1074+e.n ≤ 2097 := by cases e <;> decide
  rw [ideal,exact_power bound,Nat.pow_add,Nat.mul_comm]

theorem previous :
    (ideal .scale).bits.toNat = below.bits.toNat + 1 ∧
    below.finiteUnits = some (false,(2^971 - 2^918) * 2^1074) :=
  ⟨by kernel_rfl,by kernel_rfl⟩

theorem distinct : adjacent .scale ≠ ideal .scale := by
  intro eq
  have one := previous.1
  change adjacent .scale = _ at eq
  rw [← eq] at one
  exact Nat.ne_of_lt (Nat.lt_succ_self _) one

/-- A deliberately small family of deterministic choices at step 13.
It varies just the scale factor and does not constrain other engines. -/
def Nearby (answer : Answer) :=
  answer .low = ideal .low ∧ answer .high = ideal .high ∧
    (answer .scale = ideal .scale ∨ answer .scale = below)

theorem exact_choice : Nearby ideal := ⟨rfl,rfl,.inl rfl⟩
theorem near_choice : Nearby adjacent := ⟨rfl,rfl,.inr rfl⟩

theorem Nearby.cases (allowed : Nearby a) :
    (∀ e, a e = ideal e) ∨ (∀ e, a e = adjacent e) := by
  obtain ⟨small,large,first|second⟩ := allowed
  · left; intro e; cases e
    exact small
    exact large
    exact first
  · right; intro e; cases e
    exact small
    exact large
    exact second

theorem Nearby.within_one (allowed : Nearby a) (e : Exponent) :
    NumberExponent.Approximation (.ofNat 2) (.ofNat e.n) ∧
    (a e = ideal e ∨ (ideal e).bits.toNat = (a e).bits.toNat + 1) := by
  refine ⟨branch e,?_⟩
  rcases allowed.cases with agree|agree
  · exact .inl (agree e)
  · rw [agree e]
    cases e with
    | low | high => exact .inl rfl
    | scale => exact .inr previous.1

def huge := Number.fromMagnitude false 0x7fe1ccf385ebc8a0

theorem literal :
    GradualUnderflow.numeral ((bytes "1e+308").map Char.toNat) = some ⟨false,1,308⟩ ∧
    RoundMV.Stable ⟨false,1,308⟩ huge :=
  ⟨by kernel_rfl,RoundMV.evaluate_iff.mp (by kernel_rfl)⟩

theorem positive_overflow : ObjectBox.numeric true huge (.ofNat 2) = some .posInfinity :=
  by kernel_rfl
theorem negative_overflow : ObjectBox.numeric true huge.negate (.ofNat 3) = some .negInfinity :=
  by kernel_rfl

end JsProof.Test262.PowerBoundary
