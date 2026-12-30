import ObjectIntlRoundCompose

/-!
ECMA-402 (2026), §§16.5.13–14. Represent x as n / 10^p. A signed
magnitude m is admissible exactly on the interval [10^m, 10^(m+1)).
Cross-multiplication keeps negative exponents exact. Decimal digit count
is an inexpensive hint, checked before use.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Exponent
open Round (Decimal Raw)

def Decade (n p : Nat) (m : Int) :=
  10^p * 10^m.toNat ≤ n * 10^(-m).toNat ∧ n * 10^(-m).toNat < 10^p * 10^m.toNat * 10

def hint (n p : Nat) := (Int.ofNat (Round.decimal n).length - 1) - Int.ofNat p

def magnitude (n p : Nat) :=
  let m := hint n p
  if 10^p * 10^m.toNat ≤ n * 10^(-m).toNat ∧
      n * 10^(-m).toNat < 10^p * 10^m.toNat * 10 then some m else none

theorem interval {n p m} (ok : magnitude n p = some m) : Decade n p m := by
  unfold magnitude at ok
  dsimp only at ok
  split at ok
  next good => cases ok;exact good
  next => cases ok

/-- Scale the absolute value of a finite Decimal by 10^(-e). -/
def move (x : Decimal) (e : Int) : Decimal :=
  ⟨false,x.coefficient * 10^(-e).toNat,x.places + e.toNat⟩

structure Shifted (x : Decimal) (e : Int) (y : Decimal) : Prop where
  positive : y.negative = false
  ratio : y.coefficient * (x.denominator * 10^e.toNat) =
    (x.coefficient * 10^(-e).toNat) * y.denominator

theorem moved (x e) : Shifted x e (move x e) := by
  refine ⟨rfl,?_⟩
  simp only [move,Decimal.denominator,Nat.pow_add]

def engineering (m : Int) := (m/3)*3
def scientific (m : Int) := m

theorem floorMultiple (m : Int) : engineering m ≤ m ∧ m < (m/3 + 1)*3 :=
  ⟨Int.ediv_mul_le m (by decide),Int.lt_ediv_add_one_mul_self m (by decide)⟩

theorem negative_fraction : engineering (-4) = -6 ∧ engineering (-1) = -3 := by decide

def RawMagnitude (r : Raw) (m : Int) := Decade (r.digits * 10^r.down) r.up m

end JsProof.Objects.Intl.Exponent
