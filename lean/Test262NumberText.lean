import Test262NumberTextGrid
import Test262NumericText

/-! Formatting the chosen decimal according to Number::toString for
radix ten. A successful result also carries a check that parsing its
UTF-16 units returns the original Number, with both zeros mapped to +0. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096

namespace JsProof.Test262.NumberText
open Values

open Values.Binary64

def digits (n : Nat) : Text := (Nat.toDigits 10 n).map Char.toNat

def mantissa : Text → Text
  | [] => []
  | [d] => [d]
  | d :: ds => d :: 46 :: ds

def decimalPoint (r : Pair) : Int :=
  Int.ofNat (digits r.coefficient).length + r.power - 1074

def layout (r : Pair) : Text :=
  let ds := digits r.coefficient
  let n := decimalPoint r
  if 0 < n ∧ n ≤ 21 then
    if ds.length ≤ n.toNat then ds ++ List.replicate (n.toNat - ds.length) 48
    else ds.take n.toNat ++ 46 :: ds.drop n.toNat
  else if -6 < n ∧ n ≤ 0 then
    [48,46] ++ List.replicate n.natAbs 48 ++ ds
  else
    let exponent := n - 1
    mantissa ds ++ [101,if exponent < 0 then 45 else 43] ++ digits exponent.natAbs

def signed (neg : Bool) (ds : Text) : Text := if neg then 45 :: ds else ds

def spelling : Number → Text
  | .nan => [78,97,78]
  | .signed neg m =>
    if m.val = 0 then [48]
    else if m.val = infinity then signed neg [73,110,102,105,110,105,116,121]
    else signed neg (layout (shortest m.val))

def canonical (n : Number) : Number := if n.isZero then .posZero else n

def render (n : Number) : Option Text :=
  let text := spelling n
  if NumericText.toNumber text = some (canonical n) then some text else none

theorem render_iff {n : Number} {s : Text} :
    render n = some s ↔ spelling n = s ∧ NumericText.toNumber s = some (canonical n) := by
  rw [render]
  dsimp only
  constructor
  · intro ok
    split at ok
    next equal =>
      cases ok
      exact ⟨rfl,equal⟩
    · cases ok
  · rintro ⟨rfl,ok⟩
    rw [ite_eq_left ok]

theorem roundtrip {n : Number} {s : Text} (ok : render n = some s) :
    NumericText.toNumber s = some (canonical n) := (render_iff.mp ok).2

theorem injective_up_to_zero {a b : Number} {s : Text}
    (ha : render a = some s) (hb : render b = some s) : canonical a = canonical b :=
  Option.some.inj ((roundtrip ha).symm.trans (roundtrip hb))

theorem zero_sign_erased : render .negZero = render .posZero := rfl

end JsProof.Test262.NumberText
