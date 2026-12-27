import Test262DecimalEquiv

/-! ECMA-262 §6.1.6.1.20, decimal rendering. One unit here is
10^(-1074). Every finite binary64 magnitude is an integer in this
scale, so both the distance test and the round-trip test are exact.
The power estimate is only an optimization. Both bounds are checked
before using it, with a terminating fallback. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096

namespace JsProof.Test262.NumberText
open Values

open Values.Binary64 Decimal

def factor : Nat := 5^1074

theorem factor_positive : 0 < factor := Nat.pow_pos (by decide)

def exactValue (m : Nat) : Nat := point factor m

def atOrder (x p : Nat) : Prop := 10^p ≤ x ∧ x < 10^(p+1)

def fallback (x : Nat) : Nat → Nat
  | 0 => 0
  | p+1 => if 10^(p+1) ≤ x then p+1 else fallback x p

def order (x : Nat) : Nat :=
  let p := (x.log2 * 30103) / 100000
  if 10^p ≤ x ∧ x < 10^(p+1) then p
  else if 10^(p+1) ≤ x ∧ x < 10^(p+2) then p+1
  else fallback x x.log2

-- Nearest works in subnormal units. Here the denominator is 5^1074.
def Accepts (m d c : Nat) : Prop := Nearest (c*d) factor m

def fits (m d c : Nat) : Bool := decide (rank (c*d) factor = m)

def Best (m d c : Nat) : Prop :=
  Accepts m d c ∧ ∀ j, Accepts m d j → Preferred (exactValue m) d c j

def choose (m d : Nat) : Option Nat :=
  let x := exactValue m
  let lo := x / d
  if fits m d lo then
    if fits m d (lo+1) then some (roundEven x d) else some lo
  else if fits m d (lo+1) then some (lo+1) else none

structure Pair where
  coefficient : Nat
  power : Nat
  deriving DecidableEq, Repr

def pick (p : Nat) (previous : Unit → Pair) : Option Nat → Pair
  | some c => ⟨c,p⟩
  | none => previous ()

def search (m : Nat) : Nat → Pair
  | 0 => ⟨exactValue m,0⟩
  | p+1 => pick (p+1) (fun _ => search m p) (choose m (10^(p+1)))

def Pair.normalize (r : Pair) : Pair :=
  if r.coefficient = 10 then ⟨1,r.power+1⟩ else r

def shortest (m : Nat) : Pair :=
  (search m (order (exactValue m))).normalize

end JsProof.Test262.NumberText
